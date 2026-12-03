"""Khipu ledger simulation: quorum agreement and equivocation detection.

Replicas vote on a value per sequence position; a replica commits a value once
it holds q = n - f matching votes. Byzantine replicas equivocate (vote for both
values, to different honest partitions). We check (1) agreement among honest
replicas and (2) that every equivocation is detected from signed votes.
"""
from __future__ import annotations

import random
from dataclasses import dataclass


@dataclass(frozen=True)
class Vote:
    replica: int
    seq: int
    value: str


def detect_equivocation(votes: list[Vote]) -> set[int]:
    """Replicas that signed two different values for the same position."""
    seen: dict[tuple[int, int], str] = {}
    bad: set[int] = set()
    for v in votes:
        key = (v.replica, v.seq)
        if key in seen and seen[key] != v.value:
            bad.add(v.replica)
        seen.setdefault(key, v.value)
    return bad


def run_round(n: int, f: int, rng: random.Random, seq: int = 0) -> tuple[bool, set[int], set[int]]:
    """One adversarial round. Returns (agreement_held, byzantine_ids, detected_ids)."""
    q = n - f
    ids = list(range(n))
    rng.shuffle(ids)
    byz, honest = set(ids[:f]), ids[f:]
    cut = rng.randint(0, len(honest))
    side_a, side_b = honest[:cut], honest[cut:]

    # Honest replicas vote once (non-equivocation); each partition sees its own
    # honest votes plus the Byzantine votes crafted for it.
    view_a = [Vote(r, seq, "A") for r in side_a] + [Vote(b, seq, "A") for b in byz]
    view_b = [Vote(r, seq, "B") for r in side_b] + [Vote(b, seq, "B") for b in byz]

    commits = set()
    if len({v.replica for v in view_a}) >= q and side_a:
        commits.add("A")
    if len({v.replica for v in view_b}) >= q and side_b:
        commits.add("B")
    detected = detect_equivocation(view_a + view_b)
    return len(commits) <= 1, byz, detected


def trial(n: int, f: int, rounds: int, seed: int = 0) -> dict:
    rng = random.Random(seed)
    violations = 0
    false_pos = missed = 0
    for i in range(rounds):
        ok, byz, det = run_round(n, f, rng, seq=i)
        violations += not ok
        false_pos += len(det - byz)
        missed += len(byz - det)
    return {"n": n, "f": f, "quorum": n - f, "rounds": rounds,
            "agreement_violations": violations,
            "equivocators_missed": missed, "honest_falsely_flagged": false_pos}


if __name__ == "__main__":
    for f in (1, 2, 3, 5):
        print(trial(3 * f + 1, f, 20000, seed=f))
        print(trial(3 * f, f, 20000, seed=f))
