"""Govrnix proof-backed receipts.

Governed-inference pipeline: trust gate -> in-toto Statement v1 -> DSSE
(ECDSA P-256) -> append-only Merkle log (RFC 9162 hashing) -> offline
verification, with optional witness cosigning of signed tree heads.
"""
from .trust import geometric_trust, gate
from .dsse import Signer, Verifier, sign_envelope, verify_envelope
from .merkle import MerkleLog, verify_inclusion, verify_consistency
from .pipeline import GovernedEngine
from .witness import Witness

__all__ = [
    "geometric_trust", "gate", "Signer", "Verifier", "sign_envelope",
    "verify_envelope", "MerkleLog", "verify_inclusion", "verify_consistency",
    "GovernedEngine", "Witness",
]
