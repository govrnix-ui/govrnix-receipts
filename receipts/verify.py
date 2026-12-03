"""Offline receipt verifier. No network access is used.

Usage:
  python -m receipts.verify --key engine-pub.pem receipt.json [--witness-key w.pem]
"""
from __future__ import annotations

import argparse
import json
import math
import sys

from .dsse import INTOTO_PAYLOAD_TYPE, Verifier, canonical, verify_envelope
from .merkle import leaf_hash, verify_inclusion
from .pipeline import PREDICATE_TYPE, STATEMENT_TYPE
from .trust import geometric_trust
from .witness import COSIG_TYPE, STH_TYPE


class ReceiptError(Exception):
    pass


def verify_receipt(receipt: dict, engine: Verifier, witnesses: list[Verifier] | None = None) -> dict:
    """Raise ReceiptError on any failure; return the verified statement."""
    try:
        stmt = verify_envelope(engine, receipt["envelope"], INTOTO_PAYLOAD_TYPE)
    except Exception as e:
        raise ReceiptError(f"receipt signature invalid: {e}")
    if stmt.get("_type") != STATEMENT_TYPE or stmt.get("predicateType") != PREDICATE_TYPE:
        raise ReceiptError("not a governed-inference statement")
    p = stmt["predicate"]

    # Decision must follow from the signed evidence.
    lam = geometric_trust(p["axis_scores"])
    if not math.isclose(lam, p["lambda"], rel_tol=1e-12, abs_tol=1e-15):
        raise ReceiptError("lambda does not match axis scores")
    expected = "authorize" if lam >= p["tau"] else "refuse"
    if p["decision"] != expected:
        raise ReceiptError("decision inconsistent with lambda and tau")

    idx = receipt["log_index"]
    if p["sequence"] != idx:
        raise ReceiptError("sequence number does not match log index")

    try:
        sth = verify_envelope(engine, receipt["sth"], STH_TYPE)
    except Exception as e:
        raise ReceiptError(f"tree head signature invalid: {e}")
    root = bytes.fromhex(sth["root_hash"])
    leaf = leaf_hash(canonical(receipt["envelope"]))
    path = [bytes.fromhex(h) for h in receipt["inclusion_proof"]]
    if not verify_inclusion(idx, sth["tree_size"], leaf, path, root):
        raise ReceiptError("Merkle inclusion proof invalid")

    for w in witnesses or []:
        ok = False
        for cos in receipt.get("witness_cosignatures", []):
            try:
                c = verify_envelope(w, cos, COSIG_TYPE)
            except Exception:
                continue
            if c["tree_size"] == sth["tree_size"] and c["root_hash"] == sth["root_hash"]:
                ok = True
                break
        if not ok:
            raise ReceiptError(f"missing valid cosignature from witness {w.keyid[:12]}")
    return stmt


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Verify a Govrnix receipt offline.")
    ap.add_argument("--key", required=True, help="engine public key (PEM)")
    ap.add_argument("--witness-key", action="append", default=[], help="witness public key (PEM)")
    ap.add_argument("receipt")
    a = ap.parse_args(argv)
    with open(a.key, "rb") as fh:
        engine = Verifier.from_pem(fh.read())
    wits = []
    for path in a.witness_key:
        with open(path, "rb") as fh:
            wits.append(Verifier.from_pem(fh.read()))
    with open(a.receipt) as fh:
        receipt = json.load(fh)
    try:
        stmt = verify_receipt(receipt, engine, wits)
    except ReceiptError as e:
        print(f"FAIL: {e}")
        return 1
    p = stmt["predicate"]
    print(f"OK: seq={p['sequence']} decision={p['decision']} lambda={p['lambda']:.4f}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
