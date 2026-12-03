"""DSSE v1 envelopes signed with ECDSA P-256 / SHA-256.

Spec: https://github.com/secure-systems-lab/dsse (envelope + PAE).
"""
from __future__ import annotations

import base64
import hashlib
import json
from typing import Any

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec

INTOTO_PAYLOAD_TYPE = "application/vnd.in-toto+json"


def canonical(obj: Any) -> bytes:
    """Deterministic JSON encoding used for every hashed/signed object."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def pae(payload_type: str, payload: bytes) -> bytes:
    """DSSE Pre-Authentication Encoding."""
    t = payload_type.encode()
    return b"DSSEv1 %d %s %d %s" % (len(t), t, len(payload), payload)


def _keyid(pub: ec.EllipticCurvePublicKey) -> str:
    der = pub.public_bytes(serialization.Encoding.DER, serialization.PublicFormat.SubjectPublicKeyInfo)
    return hashlib.sha256(der).hexdigest()


class Verifier:
    def __init__(self, public_key: ec.EllipticCurvePublicKey):
        if not isinstance(public_key.curve, ec.SECP256R1):
            raise ValueError("only ECDSA P-256 keys are supported")
        self.public_key = public_key
        self.keyid = _keyid(public_key)

    @classmethod
    def from_pem(cls, pem: bytes) -> "Verifier":
        return cls(serialization.load_pem_public_key(pem))

    def to_pem(self) -> bytes:
        return self.public_key.public_bytes(
            serialization.Encoding.PEM, serialization.PublicFormat.SubjectPublicKeyInfo)

    def verify(self, message: bytes, signature: bytes) -> bool:
        try:
            self.public_key.verify(signature, message, ec.ECDSA(hashes.SHA256()))
            return True
        except InvalidSignature:
            return False


class Signer:
    def __init__(self, private_key: ec.EllipticCurvePrivateKey | None = None):
        self.private_key = private_key or ec.generate_private_key(ec.SECP256R1())
        self.verifier = Verifier(self.private_key.public_key())
        self.keyid = self.verifier.keyid

    @classmethod
    def from_pem(cls, pem: bytes) -> "Signer":
        return cls(serialization.load_pem_private_key(pem, password=None))

    def to_pem(self) -> bytes:
        return self.private_key.private_bytes(
            serialization.Encoding.PEM, serialization.PrivateFormat.PKCS8,
            serialization.NoEncryption())

    def sign(self, message: bytes) -> bytes:
        return self.private_key.sign(message, ec.ECDSA(hashes.SHA256()))


def sign_envelope(signer: Signer, payload: dict, payload_type: str = INTOTO_PAYLOAD_TYPE) -> dict:
    body = canonical(payload)
    sig = signer.sign(pae(payload_type, body))
    return {
        "payload": base64.b64encode(body).decode(),
        "payloadType": payload_type,
        "signatures": [{"keyid": signer.keyid, "sig": base64.b64encode(sig).decode()}],
    }


def verify_envelope(verifier: Verifier, envelope: dict, payload_type: str | None = None) -> dict:
    """Return the decoded payload if a signature by `verifier` is valid, else raise."""
    if payload_type is not None and envelope.get("payloadType") != payload_type:
        raise ValueError("unexpected payloadType")
    body = base64.b64decode(envelope["payload"], validate=True)
    msg = pae(envelope["payloadType"], body)
    for s in envelope.get("signatures", []):
        if s.get("keyid") == verifier.keyid and verifier.verify(msg, base64.b64decode(s["sig"])):
            return json.loads(body)
    raise ValueError("no valid signature for the given key")
