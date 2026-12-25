"""Correct a count discrepancy of one or two before the independent disk test.

The two leading power sums are accurate enough to propose points in many
well-scaled examples. Their differences are *never* a certificate. The
caller still has to prove all disks disjoint and charge all displacements.
"""

import cmath

import numpy as np

from .local import Retry


def _expected(a, z, gap):
    """Estimate the missing or extra multiset, in either coordinate chart."""
    # Try the endpoint with the larger denominator. Reversing the polynomial
    # interchanges the roots with their reciprocals.
    reverse = abs(a[0]) > abs(a[-1]) and a[0] != 0 and np.all(z != 0)
    c, v = (a[::-1], 1.0 / z) if reverse else (a, z)
    s1 = -c[-2] / c[-1]
    sign = 1 if gap > 0 else -1
    r1 = complex(sign * (s1 - np.sum(v)))
    real = c.dtype.kind == "f"
    if real:
        # The reflected search emits adjacent conjugate pairs. Ignore
        # small symmetry defects in the two sums of the tentative list.
        r1 = r1.real
    if abs(gap) == 1:
        hints = [r1]
    else:
        s2 = s1 * s1 - 2 * (c[-3] / c[-1])
        r2 = complex(sign * (s2 - np.sum(v * v)))
        if real:
            r2 = r2.real
        d = cmath.sqrt(2 * r2 - r1 * r1)
        hints = [0.5 * (r1 + d), 0.5 * (r1 - d)]
    hints = np.asarray(hints, dtype=np.complex128)
    return 1.0 / hints if reverse else hints


def correct(a, z):
    """Return n tentative points after one bounded correction, or raise Retry.

    z must contain *all* discoveries, even if there were more than n.
    """
    n = len(a) - 1
    gap = n - len(z)
    if n < 2 or abs(gap) > 2 or not a[-1]:
        raise Retry("outside the two-moment proposal budget")
    if not gap:
        return z
    try:
        with np.errstate(over="raise", invalid="raise", divide="raise", under="ignore"):
            hints = _expected(a, z, gap)
            if not np.isfinite(hints).all():
                raise Retry("nonfinite moment correction")
            if gap > 0:
                return np.concatenate((z, hints))
            # Drop distinct occurrences of the estimated excess points.
            keep = np.ones(len(z), dtype=bool)
            for point in hints:
                distance = np.abs(z - point)
                distance[~keep] = np.inf
                j = int(distance.argmin())
                if not np.isfinite(distance[j]):
                    raise Retry("no finite excess point")
                keep[j] = False
            return z[keep]
    except (FloatingPointError, ZeroDivisionError, OverflowError) as exc:
        raise Retry("ill-scaled moment correction") from exc
