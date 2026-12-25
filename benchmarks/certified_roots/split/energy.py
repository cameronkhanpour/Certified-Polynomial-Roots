"""Deterministic error budget for rounding a whole list of factors.

For n positive and relative errors at most eta before restoring exact
origin factors, both product errors are at most 2*n*sqrt(n+1)*eta when
this bound is at most one. See CertifiedRoots.Bounds.RowEnergy.norms in Lean.
"""
from __future__ import annotations

from operator import index


def reserve(n: int) -> int:
    """Exact ceil(log2(n * sqrt(n+1))) for positive integer n.

    A fractional root error below 2**(-bits-reserve(n)-2) therefore
    consumes at most half the target. No approximate logarithm at ties.
    """
    n = index(n)
    if n < 1:
        raise ValueError("the root count must be positive")
    return ((n * n * (n + 1) - 1).bit_length() + 1) // 2
