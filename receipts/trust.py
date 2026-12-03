"""Equal-weight geometric trust aggregate and authorization gate."""
from __future__ import annotations

import math
from typing import Mapping


def geometric_trust(scores: Mapping[str, float]) -> float:
    """Lambda_k(x) = (prod x_i)^(1/k) over axis scores in [0, 1].

    Zero absorption: any axis at 0 forces 0, so one failed check vetoes trust.
    """
    if not scores:
        raise ValueError("at least one trust axis is required")
    vals = list(scores.values())
    for name, v in scores.items():
        if not (isinstance(v, (int, float)) and 0.0 <= v <= 1.0) or math.isnan(v):
            raise ValueError(f"axis {name!r} must be in [0, 1], got {v!r}")
    if any(v == 0.0 for v in vals):
        return 0.0
    # log-space for numerical stability
    return math.exp(sum(math.log(v) for v in vals) / len(vals))


def gate(scores: Mapping[str, float], tau: float) -> tuple[bool, float]:
    """Authorize iff Lambda_k(x) >= tau. Deterministic given the scores."""
    if not 0.0 <= tau <= 1.0:
        raise ValueError("tau must be in [0, 1]")
    lam = geometric_trust(scores)
    return lam >= tau, lam
