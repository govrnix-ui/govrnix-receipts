"""Benchmark the receipt pipeline. Prints JSON.

python -m receipts.bench --n 1000 --prefill 10000
"""
from __future__ import annotations

import argparse
import json
import os
import platform
import random
import statistics
import time

import cryptography

from .dsse import Signer, canonical
from .merkle import MerkleLog
from .pipeline import GovernedEngine
from .trust import gate
from .verify import verify_receipt
from .witness import Witness


def _stats(xs: list[float]) -> dict:
    xs = sorted(xs)
    return {"median_ms": round(statistics.median(xs) * 1e3, 3),
            "p99_ms": round(xs[int(0.99 * (len(xs) - 1))] * 1e3, 3)}


def _cpu() -> str:
    try:
        with open("/proc/cpuinfo") as fh:
            for line in fh:
                if line.startswith("model name"):
                    return line.split(":", 1)[1].strip()
    except OSError:
        pass
    return platform.processor() or "unknown"


def run(n: int, prefill: int, seed: int = 0) -> dict:
    rng = random.Random(seed)
    axes = lambda: {k: rng.uniform(0.5, 1.0) for k in ("confidence", "policy", "freshness", "provenance")}
    signer, log = Signer(), MerkleLog()
    eng = GovernedEngine(signer, log, tau=0.7)
    for i in range(prefill):
        log.append(f"prefill-{i}".encode())

    t_gate, t_e2e, t_verify, sizes = [], [], [], []
    receipts = []
    start = time.perf_counter()
    for i in range(n):
        a = axes()
        t0 = time.perf_counter()
        gate(a, 0.7)
        t_gate.append(time.perf_counter() - t0)
        t0 = time.perf_counter()
        r = eng.govern(f"request-{i}", f"response-{i}", a)
        t_e2e.append(time.perf_counter() - t0)
        receipts.append(r)
    wall = time.perf_counter() - start

    for r in receipts:
        sizes.append(len(canonical(r)))
        t0 = time.perf_counter()
        verify_receipt(r, signer.verifier)
        t_verify.append(time.perf_counter() - t0)

    w = Witness(signer.verifier)
    w.cosign(eng.signed_tree_head(), [])
    log.append(b"x")
    sth = eng.signed_tree_head()
    t0 = time.perf_counter()
    w.cosign(sth, log.consistency_proof(log.size - 1))
    t_wit = time.perf_counter() - t0

    return {
        "environment": {"cpu": _cpu(), "cores": os.cpu_count(), "os": platform.platform(),
                        "python": platform.python_version(), "cryptography": cryptography.__version__},
        "config": {"requests": n, "log_prefill": prefill, "axes": 4, "tau": 0.7},
        "gate": _stats(t_gate),
        "govern_end_to_end": _stats(t_e2e),
        "offline_verify": _stats(t_verify),
        "witness_cosign_ms": round(t_wit * 1e3, 3),
        "receipt_bytes": {"median": int(statistics.median(sizes)), "max": max(sizes)},
        "throughput_receipts_per_s": round(n / wall, 1),
        "final_log_size": log.size,
    }


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=1000)
    ap.add_argument("--prefill", type=int, default=10000)
    a = ap.parse_args()
    print(json.dumps(run(a.n, a.prefill), indent=2))
