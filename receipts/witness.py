"""Independent witness that cosigns signed tree heads only after checking that
the log grew append-only (RFC 9162 consistency proof). Defends against
split-view attacks by a dishonest log operator."""
from __future__ import annotations

from .dsse import Signer, Verifier, sign_envelope, verify_envelope
from .merkle import verify_consistency

STH_TYPE = "application/vnd.govrnix.sth+json"
COSIG_TYPE = "application/vnd.govrnix.cosignature+json"


class Witness:
    def __init__(self, log_verifier: Verifier, signer: Signer | None = None):
        self.log_verifier = log_verifier
        self.signer = signer or Signer()
        self.size = 0
        self.root: bytes | None = None

    def cosign(self, sth_envelope: dict, consistency_proof: list[bytes]) -> dict:
        sth = verify_envelope(self.log_verifier, sth_envelope, STH_TYPE)
        size, root = sth["tree_size"], bytes.fromhex(sth["root_hash"])
        if size < self.size:
            raise ValueError("tree shrank: refusing to cosign")
        if self.size and not verify_consistency(self.size, size, self.root, root, consistency_proof):
            raise ValueError("inconsistent tree head: possible split view")
        self.size, self.root = size, root
        return sign_envelope(self.signer, {"tree_size": size, "root_hash": sth["root_hash"],
                                           "log_keyid": self.log_verifier.keyid}, COSIG_TYPE)
