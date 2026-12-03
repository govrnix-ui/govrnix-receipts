"""Append-only Merkle log with RFC 9162 hashing, inclusion and consistency proofs.

Leaf hash  = SHA-256(0x00 || data)
Node hash  = SHA-256(0x01 || left || right)
"""
from __future__ import annotations

import hashlib
import json
import os
from typing import Iterable


def leaf_hash(data: bytes) -> bytes:
    return hashlib.sha256(b"\x00" + data).digest()


def node_hash(left: bytes, right: bytes) -> bytes:
    return hashlib.sha256(b"\x01" + left + right).digest()


def _split(n: int) -> int:
    """Largest power of two strictly less than n (n >= 2)."""
    k = 1
    while k << 1 < n:
        k <<= 1
    return k


def mth(leaves: list[bytes]) -> bytes:
    n = len(leaves)
    if n == 0:
        return hashlib.sha256(b"").digest()
    if n == 1:
        return leaves[0]
    k = _split(n)
    return node_hash(mth(leaves[:k]), mth(leaves[k:]))


def _path(m: int, leaves: list[bytes]) -> list[bytes]:
    n = len(leaves)
    if n <= 1:
        return []
    k = _split(n)
    if m < k:
        return _path(m, leaves[:k]) + [mth(leaves[k:])]
    return _path(m - k, leaves[k:]) + [mth(leaves[:k])]


def _subproof(m: int, leaves: list[bytes], b: bool) -> list[bytes]:
    n = len(leaves)
    if m == n:
        return [] if b else [mth(leaves)]
    k = _split(n)
    if m <= k:
        return _subproof(m, leaves[:k], b) + [mth(leaves[k:])]
    return _subproof(m - k, leaves[k:], False) + [mth(leaves[:k])]


def verify_inclusion(index: int, size: int, leaf: bytes, path: Iterable[bytes], root: bytes) -> bool:
    """RFC 9162 section 2.1.3.2."""
    if index >= size:
        return False
    fn, sn, r = index, size - 1, leaf
    for p in path:
        if sn == 0:
            return False
        if fn & 1 or fn == sn:
            r = node_hash(p, r)
            if not fn & 1:
                while not fn & 1 and fn != 0:
                    fn >>= 1
                    sn >>= 1
        else:
            r = node_hash(r, p)
        fn >>= 1
        sn >>= 1
    return sn == 0 and r == root


def verify_consistency(first: int, second: int, first_root: bytes, second_root: bytes,
                       proof: list[bytes]) -> bool:
    """RFC 9162 section 2.1.4.2 (first >= 1)."""
    if first < 1 or first > second:
        return False
    if first == second:
        return not proof and first_root == second_root
    proof = list(proof)
    if first & (first - 1) == 0:  # exact power of two
        proof = [first_root] + proof
    if not proof:
        return False
    fn, sn = first - 1, second - 1
    while fn & 1:
        fn >>= 1
        sn >>= 1
    fr = sr = proof[0]
    for c in proof[1:]:
        if sn == 0:
            return False
        if fn & 1 or fn == sn:
            fr = node_hash(c, fr)
            sr = node_hash(c, sr)
            if not fn & 1:
                while not fn & 1 and fn != 0:
                    fn >>= 1
                    sn >>= 1
        else:
            sr = node_hash(sr, c)
        fn >>= 1
        sn >>= 1
    return sn == 0 and fr == first_root and sr == second_root


class MerkleLog:
    """Append-only log. Entries carry a strictly increasing sequence number and a
    back-pointer to the previous leaf (edges only point to lower indices)."""

    def __init__(self, path: str | None = None):
        self.path = path
        self._leaves: list[bytes] = []
        self._cache: dict[tuple[int, int], bytes] = {}
        if path and os.path.exists(path):
            with open(path) as fh:
                for i, line in enumerate(fh):
                    rec = json.loads(line)
                    if rec["seq"] != i:
                        raise ValueError(f"log corrupt: expected seq {i}, got {rec['seq']}")
                    self._leaves.append(bytes.fromhex(rec["leaf"]))

    @property
    def size(self) -> int:
        return len(self._leaves)

    def last_leaf(self) -> bytes | None:
        return self._leaves[-1] if self._leaves else None

    def append(self, data: bytes) -> int:
        h = leaf_hash(data)
        seq = len(self._leaves)
        self._leaves.append(h)
        if self.path:
            with open(self.path, "a") as fh:
                fh.write(json.dumps({"seq": seq, "leaf": h.hex()}) + "\n")
        return seq

    def _range(self, lo: int, hi: int) -> bytes:
        """MTH of leaves[lo:hi]; complete power-of-two subtrees are immutable and cached."""
        n = hi - lo
        if n == 1:
            return self._leaves[lo]
        pow2 = n & (n - 1) == 0
        if pow2 and (lo, n) in self._cache:
            return self._cache[(lo, n)]
        k = _split(n)
        h = node_hash(self._range(lo, lo + k), self._range(lo + k, hi))
        if pow2:
            self._cache[(lo, n)] = h
        return h

    def root(self, size: int | None = None) -> bytes:
        size = self.size if size is None else size
        if size == 0:
            return hashlib.sha256(b"").digest()
        return self._range(0, size)

    def inclusion_proof(self, index: int, size: int | None = None) -> list[bytes]:
        size = self.size if size is None else size
        if not 0 <= index < size <= self.size:
            raise IndexError("index out of range")
        out, lo, hi, m = [], 0, size, index
        while hi - lo > 1:
            k = _split(hi - lo)
            if m < k:
                out.append(self._range(lo + k, hi))
                hi = lo + k
            else:
                out.append(self._range(lo, lo + k))
                lo, m = lo + k, m - k
        return out[::-1]

    def consistency_proof(self, first: int, second: int | None = None) -> list[bytes]:
        second = self.size if second is None else second
        if not 1 <= first <= second <= self.size:
            raise ValueError("invalid tree sizes")
        out, lo, hi, m, b = [], 0, second, first, True
        while m != hi - lo:
            k = _split(hi - lo)
            if m <= k:
                out.append(self._range(lo + k, hi))
                hi = lo + k
            else:
                out.append(self._range(lo, lo + k))
                lo, m, b = lo + k, m - k, False
        if not b:
            out.append(self._range(lo, hi))
        return out[::-1]
