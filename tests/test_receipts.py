import base64
import copy
import json

import pytest

from receipts import GovernedEngine, MerkleLog, Signer, Witness, gate, geometric_trust
from receipts.dsse import sign_envelope, verify_envelope
from receipts.ledger_sim import trial
from receipts.merkle import leaf_hash, mth, verify_consistency, verify_inclusion
from receipts.verify import ReceiptError, main, verify_receipt

AXES = {"confidence": 0.9, "policy": 1.0, "freshness": 0.8}


def test_geometric_trust_and_zero_absorption():
    assert geometric_trust({"a": 1.0, "b": 0.25}) == pytest.approx(0.5)
    assert geometric_trust({"a": 1.0, "b": 0.0}) == 0.0
    assert gate({"a": 0.9}, 0.9) == (True, pytest.approx(0.9))
    with pytest.raises(ValueError):
        geometric_trust({"a": 1.5})


def test_max_is_not_lambda():  # paper Proposition 1 witness
    assert max(1.0, 0.25) == 1.0 != geometric_trust({"a": 1.0, "b": 0.25})


def test_dsse_roundtrip_and_tamper():
    s = Signer()
    env = sign_envelope(s, {"x": 1})
    assert verify_envelope(s.verifier, env) == {"x": 1}
    bad = copy.deepcopy(env)
    bad["payload"] = base64.b64encode(b'{"x":2}').decode()
    with pytest.raises(ValueError):
        verify_envelope(s.verifier, bad)
    with pytest.raises(ValueError):
        verify_envelope(Signer().verifier, env)


@pytest.mark.parametrize("n", range(1, 40))
def test_inclusion_all_indices(n):
    log = MerkleLog()
    for i in range(n):
        log.append(str(i).encode())
    root = log.root()
    for i in range(n):
        assert verify_inclusion(i, n, leaf_hash(str(i).encode()), log.inclusion_proof(i), root)
    assert not verify_inclusion(0, n, leaf_hash(b"evil"), log.inclusion_proof(0), root)


def test_consistency_all_sizes():
    log = MerkleLog()
    for i in range(33):
        log.append(str(i).encode())
    for m in range(1, 34):
        for n in range(m, 34):
            assert verify_consistency(m, n, log.root(m), log.root(n), log.consistency_proof(m, n))
    forged = MerkleLog()
    for i in range(20):
        forged.append(b"x" + str(i).encode())
    assert not verify_consistency(10, 20, log.root(10), forged.root(20), log.consistency_proof(10, 20))


def test_log_persistence_and_monotone_seq(tmp_path):
    p = tmp_path / "log.jsonl"
    log = MerkleLog(str(p))
    for i in range(5):
        assert log.append(bytes([i])) == i
    again = MerkleLog(str(p))
    assert again.size == 5 and again.root() == log.root()
    lines = p.read_text().splitlines()
    lines[2], lines[3] = lines[3], lines[2]
    p.write_text("\n".join(lines) + "\n")
    with pytest.raises(ValueError):
        MerkleLog(str(p))


def _engine(tau=0.8):
    return GovernedEngine(Signer(), MerkleLog(), tau=tau)


def test_end_to_end_authorize_and_refuse():
    eng = _engine()
    ok = eng.govern("q1", "a1", AXES)
    no = eng.govern("q2", "a2", {**AXES, "policy": 0.0})
    for r in (ok, no):
        r = eng.refresh_proof(r)
        verify_receipt(r, eng.signer.verifier)
    assert verify_receipt(eng.refresh_proof(no), eng.signer.verifier)["predicate"]["decision"] == "refuse"


def test_tampered_receipts_fail():
    eng = _engine()
    r = eng.govern("q", "a", AXES)
    stmt = json.loads(base64.b64decode(r["envelope"]["payload"]))
    stmt["predicate"]["decision"] = "refuse"
    forged = copy.deepcopy(r)
    forged["envelope"]["payload"] = base64.b64encode(json.dumps(stmt).encode()).decode()
    with pytest.raises(ReceiptError):
        verify_receipt(forged, eng.signer.verifier)
    wrong_idx = {**r, "log_index": 1}
    with pytest.raises(ReceiptError):
        verify_receipt(wrong_idx, eng.signer.verifier)


def test_decision_must_match_evidence():
    s = Signer()
    eng = GovernedEngine(s, MerkleLog(), tau=0.99)
    r = eng.govern("q", "a", AXES)  # lambda < 0.99 -> refuse
    stmt = json.loads(base64.b64decode(r["envelope"]["payload"]))
    stmt["predicate"]["decision"] = "authorize"
    # Re-signed by the engine itself: signature valid, but decision contradicts evidence.
    env = sign_envelope(s, stmt)
    eng2 = GovernedEngine(s, MerkleLog(), tau=0.99)
    from receipts.dsse import canonical
    eng2.log.append(canonical(env))
    bad = {"envelope": env, "log_index": 0,
           "inclusion_proof": [], "sth": eng2.signed_tree_head()}
    with pytest.raises(ReceiptError, match="decision"):
        verify_receipt(bad, s.verifier)


def test_witness_blocks_split_view():
    eng = _engine()
    w = Witness(eng.signer.verifier)
    r = eng.govern("q", "a", AXES)
    cos = w.cosign(r["sth"], [])
    r["witness_cosignatures"] = [cos]
    verify_receipt(r, eng.signer.verifier, [w.signer.verifier])
    # Operator forks history: same size-1 prefix replaced, then grows.
    fork = GovernedEngine(eng.signer, MerkleLog(), tau=0.8)
    fork.govern("other", "x", AXES)
    fork.govern("q3", "a3", AXES)
    with pytest.raises(ValueError, match="split view"):
        w.cosign(fork.signed_tree_head(), fork.log.consistency_proof(1, 2))
    # Honest growth is accepted.
    eng.govern("q2", "a2", AXES)
    w.cosign(eng.signed_tree_head(), eng.log.consistency_proof(1, 2))
    # Receipt without required cosignature fails.
    r2 = eng.refresh_proof(r)
    r2["witness_cosignatures"] = []
    with pytest.raises(ReceiptError, match="witness"):
        verify_receipt(r2, eng.signer.verifier, [w.signer.verifier])


def test_cli(tmp_path):
    eng = _engine()
    r = eng.govern("q", "a", AXES)
    (tmp_path / "pub.pem").write_bytes(eng.signer.verifier.to_pem())
    (tmp_path / "r.json").write_text(json.dumps(r))
    assert main(["--key", str(tmp_path / "pub.pem"), str(tmp_path / "r.json")]) == 0
    r["log_index"] = 5
    (tmp_path / "r.json").write_text(json.dumps(r))
    assert main(["--key", str(tmp_path / "pub.pem"), str(tmp_path / "r.json")]) == 1


@pytest.mark.parametrize("f", [1, 2, 3])
def test_ledger_agreement(f):
    safe = trial(3 * f + 1, f, 3000, seed=f)
    assert safe["agreement_violations"] == 0
    assert safe["equivocators_missed"] == 0 and safe["honest_falsely_flagged"] == 0
    unsafe = trial(3 * f, f, 3000, seed=f)
    assert unsafe["agreement_violations"] > 0  # bound is tight
