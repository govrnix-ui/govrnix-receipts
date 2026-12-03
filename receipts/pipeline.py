"""Governed-inference engine: gate -> in-toto Statement -> DSSE -> Merkle log.

Both authorizations and refusals are signed and logged, so suppressing or
forging a refusal is detectable.
"""
from __future__ import annotations

import hashlib
import time
from typing import Mapping

from .dsse import Signer, canonical, sign_envelope
from .merkle import MerkleLog
from .trust import gate
from .witness import STH_TYPE

STATEMENT_TYPE = "https://in-toto.io/Statement/v1"
PREDICATE_TYPE = "https://govrnix.com/attestation/governed-inference/v1"


def sha256_hex(data: bytes | str) -> str:
    if isinstance(data, str):
        data = data.encode()
    return hashlib.sha256(data).hexdigest()


class GovernedEngine:
    def __init__(self, signer: Signer, log: MerkleLog, tau: float, policy_id: str = "default"):
        self.signer, self.log, self.tau, self.policy_id = signer, log, tau, policy_id

    def signed_tree_head(self) -> dict:
        return sign_envelope(self.signer, {
            "tree_size": self.log.size,
            "root_hash": self.log.root().hex(),
            "timestamp": int(time.time()),
        }, STH_TYPE)

    def govern(self, request: str, response: str | None, axis_scores: Mapping[str, float],
               energy_wh: float | None = None) -> dict:
        authorized, lam = gate(axis_scores, self.tau)
        prev = self.log.last_leaf()
        statement = {
            "_type": STATEMENT_TYPE,
            "subject": [{"name": "request", "digest": {"sha256": sha256_hex(request)}}]
            + ([{"name": "response", "digest": {"sha256": sha256_hex(response)}}]
               if authorized and response is not None else []),
            "predicateType": PREDICATE_TYPE,
            "predicate": {
                "decision": "authorize" if authorized else "refuse",
                "lambda": lam,
                "tau": self.tau,
                "axis_scores": dict(axis_scores),
                "policy_id": self.policy_id,
                "sequence": self.log.size,
                "prev_leaf": prev.hex() if prev else None,
                "timestamp": time.time(),
                # Declared value (SCI-style), not an audited measurement.
                "energy_wh_declared": energy_wh,
            },
        }
        envelope = sign_envelope(self.signer, statement)
        index = self.log.append(canonical(envelope))
        return {
            "envelope": envelope,
            "log_index": index,
            "inclusion_proof": [h.hex() for h in self.log.inclusion_proof(index)],
            "sth": self.signed_tree_head(),
        }

    def refresh_proof(self, receipt: dict) -> dict:
        """Re-anchor a receipt to the current tree head."""
        return {**receipt,
                "inclusion_proof": [h.hex() for h in self.log.inclusion_proof(receipt["log_index"])],
                "sth": self.signed_tree_head()}
