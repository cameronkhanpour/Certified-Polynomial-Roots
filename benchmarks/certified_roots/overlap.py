"""Overlapping blocks. An opt-in, fail-closed extension to arbitrary rows.

Try P close to (u(X) + X**s v(X)) h(X**s) with a preserved leading
coefficient. Both contributions to a block may be nonzero. The proposal
can be inaccurate. The certificate checks the entire input afresh.
"""
from __future__ import annotations

from dataclasses import dataclass
from math import frexp, inf, isqrt, ldexp, nextafter
from operator import index

import numpy as np
from flint import acb, arb, ctx

from select_roots import _inputs, solve_select
from uniform_roots import UniformResult
from . import orbits, proposed
from .split.local import Retry, precision_lock, two


@dataclass(frozen=True)
class Report:
    stride: int
    degrees: tuple[int, int]
    factor_bits: int
    model_bound: float
    factor_bound: float
    expansion: str
    native: bool


def _propose(a, s):
    """Infer two independent basis blocks using a selected minor."""
    t, rem = divmod(len(a) - 1, s)
    tail = rem + 1
    if t < 2 or s < 2 or not a[0]:
        raise Retry("need three blocks and nonzero endpoints")
    rows = a[: t * s].reshape(t, s)
    x = rows[0]
    y = np.zeros_like(x)
    y[:tail] = a[t * s :]
    i = int(np.argmax(np.abs(x)))
    with np.errstate(all="ignore"):
        minors = x[i] * y - x * y[i]
        j = int(np.argmax(np.abs(minors)))
        det = minors[j]
        if not det or not np.isfinite(det):
            raise Retry("dependent end blocks")
        beta = (x[i] * rows[1, j] - x[j] * rows[1, i]) / det
        if not beta or not np.isfinite(beta):
            raise Retry("no second column")
        h = (rows[:, i] * y[j] - rows[:, j] * y[i]) / det
        h[0], h[-1] = 1.0, 1.0 / beta
        v = y * beta
        g = np.concatenate((x, v[:tail]))
        if not g[-1] or not h[-1] or not np.isfinite(g).all() or not np.isfinite(h).all():
            raise Retry("nonfinite model")
        # A failed heuristic can only discard the proposal. The later
        # full residual bound is mandatory even on an exact sample fit.
        if s > 2:
            k = next(k for k in (0, 1, 2) if k != i and k != j)
            r = min(5, t - 1)
            z = x[k] * h[r] + v[k] * h[r - 1]
            if abs(z - rows[r, k]) > 1.0e-6 * max(1.0, abs(z), abs(rows[r, k])):
                raise Retry("sample inconsistent")
    return g, h


def _peak(x):
    return float(np.max(np.abs(x.view(np.float64))))


def _residual(a, g, h, s):
    """Maximal computed component error using bounded-size temporaries."""
    t = len(h)
    tail = len(g) - s
    rows = a[: t * s].reshape(t, s)
    peak = _peak(g[s:] * h[-1] - a[t * s :])
    step = max(1, 65536 // s)
    for j in range(0, t, step):
        end = min(j + step, t)
        z = rows[j:end] - h[j:end, None] * g[:s]
        k = max(1, j)
        z[k - j :, :tail] -= h[k - 1 : end - 1, None] * g[s:]
        peak = max(peak, _peak(z))
    return peak


def _budget(a, g, h, s, b):
    """Absolute coefficient error, then transfer by two directional mass scans."""
    n = len(a) - 1
    if len(g) - 1 + s * (len(h) - 1) != n or not s < len(g) <= 2 * s:
        raise Retry("inconsistent model dimensions")
    A, G, H = map(_peak, (a, g, h))
    if not all(0 < x <= 2.0**200 for x in (A, G, H)):
        raise Retry("unsupported scale")
    k = proposed._factor(a)
    if not 1 <= k < n:
        raise Retry("no positive two-scan bound")
    with np.errstate(under="ignore"):
        r = _residual(a, g, h, s)
    with precision_lock, ctx.workprec(224):
        scale = acb(complex(a[-1])) / (acb(complex(g[-1])) * acb(complex(h[-1])))
        if not scale.is_finite():
            raise Retry("invalid leader correction")
        d = arb(A) / k
        # Each component of the sum has at most four real products.
        # 32u covers the products, their sums and two subtractions.
        m = 4 * arb(G) * arb(H)
        residual = 2 * (arb(r) + two(-48) * (arb(A) + m) + two(-1000))
        model = (residual + abs(scale - 1) * m) / d
        if not model < two(-b - 2):
            raise Retry("row outside approximation budget")
        gain = abs(scale) * m / d
        bits = b + 3
        while bits <= 1074:
            e = two(-bits)
            factors = gain * (2 * e + e * e)
            if factors <= two(-b - 2):
                return (
                    bits,
                    nextafter(float(model.upper()), inf),
                    nextafter(float(factors.upper()), inf),
                )
            bits += 1
    raise Retry("insufficient compressed precision")


def _attempt(a, tol, s, native):
    n = len(a) - 1
    if n > proposed._LIMIT:
        raise Retry("outside certified finite scan range")
    b = 1 - frexp(tol)[1]
    g, h = _propose(a, s)
    bits, model, factors = _budget(a, g, h, s, b)
    eps = ldexp(1.0, -bits)
    low = solve_select(g, eps)
    high = solve_select(h, eps)
    if not all(0 <= y.envelope <= eps for y in (low, high)):
        raise Retry("compressed factor budget")
    roots, p, engine, accelerated = orbits._lift_factors(
        n, s, b, low.dyadic_roots(), high.dyadic_roots(), native, "auto"
    )
    report = Report(s, (len(g) - 1, len(h) - 1), bits, model, factors, engine, accelerated)
    error = ldexp(1.0, -b)
    return UniformResult(
        roots, error, error, "local", "roots-overlap", report, uniform=error, proof="overlap"
    )


def solve(a, tolerance=1.0e-10, *, stride=None, require=False, native=True):
    """Use a square-root stride by default. A miss invokes the proposed method.

    Pass require=True for just the overlapping construction. The cost bound
    in Corollary 6.3 requires certified factors of the stated degrees.
    """
    c, tol = _inputs(a, tolerance)
    s = isqrt(len(c) - 1) + 1 if stride is None else index(stride)
    if stride is not None and not 2 <= s < len(c):
        raise ValueError("expected 2 <= stride <= degree")
    try:
        return _attempt(c, tol, s, native)
    except Retry:
        if require:
            raise
    return proposed.solve(c, tol)
