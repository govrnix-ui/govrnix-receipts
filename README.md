# Proof-backed receipts

Artifact for *Accountable Autonomy Through Proof-Backed Receipts and Conditional Guarantees*.

| Component | File |
|---|---|
| Trust gate, Λ = geometric mean, zero absorption | `receipts/trust.py` |
| in-toto Statement v1 inside a DSSE envelope, ECDSA P-256 | `receipts/pipeline.py`, `receipts/dsse.py` |
| Append-only Merkle log (RFC 9162 hashing, inclusion + consistency proofs) | `receipts/merkle.py` |
| Witness cosigning of tree heads (split-view defence) | `receipts/witness.py` |
| Offline verifier | `receipts/verify.py` |
| Khipu ledger simulation + equivocation detector | `receipts/ledger_sim.py` |
| Benchmark | `receipts/bench.py`, results in `receipts/results/` |
| Lean 4 proofs (no Mathlib, no project axioms) | `proofs/GovrnixProofs.lean` |

Both authorizations **and refusals** are signed and logged.

```bash
pip install "cryptography>=42" pytest
python -m pytest tests/test_receipts.py -q
python -m receipts.bench --n 1000 --prefill 10000
python -m receipts.ledger_sim
python -m receipts.verify --key engine-pub.pem receipt.json [--witness-key witness-pub.pem]

cd proofs && lake build   # requires elan; prints #print axioms for each result
```
