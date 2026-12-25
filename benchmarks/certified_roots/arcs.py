"""Analytic deformations of one orbit.

The two edge polynomials need not share a factor or symmetry. A small
logarithmic correction defines a separate root at each angle. Enclosed
series coefficients and a uniform analytic tail certify a whole arc at once.
"""
from __future__ import annotations

import ctypes as ct
from dataclasses import dataclass
from functools import lru_cache
from math import frexp, ldexp
from pathlib import Path
import sys

from flint import acb, acb_poly, acb_series, arb, ctx
import numpy as np

from recovery import LIBEXT
from select_roots import _inputs
from uniform_roots import UniformResult
from . import orbits, proposed
from .split.charts import fixed, lift
from .split.local import Retry, precision_lock, two


@dataclass(frozen=True)
class Report:
    width: int
    chunk: int
    orders: int
    work_bits: int
    limbs: int
    native: bool


@lru_cache(maxsize=1)
def _kernel():
    if sys.byteorder != "little":
        return None
    path = Path(__file__).resolve().parents[2] / "build" / ("certified_roots_arcs." + LIBEXT)
    try:
        f = ct.CDLL(str(path)).certified_roots_arc_expand
    except (OSError, AttributeError):
        return None
    f.argtypes = [ct.c_void_p] * 2 + [ct.c_size_t] * 3
    f.restype = ct.c_int
    return f


def _edges(a):
    n = len(a) - 1
    if n < 160 or not a[0]:
        raise Retry("need two nonzero distant endpoints")
    nz = np.flatnonzero(a[1:-1]) + 1
    d = int(np.minimum(nz, n - nz).max(initial=1))
    if d > n // 160 or d * d > n:
        raise Retry("edge strips too wide")

    # Identical absolute components in either order ensure equal moduli
    # without squared binary64 products, even for subnormal inputs.
    def signature(x):
        return sorted((abs(x.real), abs(x.imag)))

    if signature(a[0]) != signature(a[-1]):
        raise Retry("unmatched endpoint magnitudes")

    def edge(seq):
        c = acb(complex(seq[0]))
        f = [acb(1)] + [acb(complex(x)) / c for x in seq[1:]]
        # Equality at 1/4 is accepted only for an exact ball.
        if not sum((abs(x) for x in f[1:]), arb(0)) <= two(-2):
            raise Retry("edge mass exceeds one quarter")
        while len(f) > 1 and f[-1].is_zero():
            f.pop()
        return f

    return d, edge(a[: d + 1]), edge(a[::-1][: d + 1])


def _center(omega, n, low, high, prec):
    """Certify the exact fixed point by the residual, regardless of Newton."""
    f, g = low[0], high[0]
    df, dg = low[1], high[1]
    u = acb(0)
    for _ in range(prec.bit_length() + 2):
        z = omega * (u / n).exp()
        y = 1 / z
        a, b = f(z), g(y)
        err = a.log() - b.log() - u
        if not u.abs_upper() < 1 or not err.is_finite():
            raise Retry("inconclusive branch")
        if err.abs_upper() <= two(16 - prec):
            r = 2 * err.abs_upper()
            box = u + acb(arb(0, r), arb(0, r))
            return omega * (box / n).exp()
        slope = (z * df(z) / a + y * dg(y) / b) / n
        u = (u + err / (1 - slope)).mid()
    raise Retry("unresolved center residual")


def _series_log(f, x):
    if len(f) == 1:
        return acb_series([0])
    h = f[-1] * x + f[-2]
    for c in reversed(f[:-2]):
        h = h * x + c
    return h.log()


def _polynomial(z, n, f, g, radius, bits, w):
    """Dyadic Taylor polynomial about an integer center, with a weighted check."""
    x = acb_series([0, 1])
    v = z + x
    # Subtract the exact constant analytically. The inverse maps a change
    # in root index to a change in z, not to a change in log(z).
    a = n * (1 + x / z).log() - _series_log(f, v) + _series_log(g, 1 / v)
    a = a / acb(0, 2 * arb.pi())
    a[0] = 0
    if not a[1].abs_lower() > 0:
        raise Retry("singular series")
    h = a.reversion()
    if h.prec != ctx.cap:
        raise Retry("series truncated")
    h[0] = z
    error, coeff = arb(0), []
    weight = 1
    for j in range(ctx.cap):
        v = h[j]
        if not v.is_finite():
            raise Retry("nonfinite coefficient")
        c = fixed(v, bits)
        error += (v - lift(c, bits)).abs_upper() * weight
        coeff.append(c)
        weight *= radius
    if not error <= two(-w):
        raise Retry("series budget")
    return coeff


def _differences(coeff, first):
    # Difference of a polynomial of degree m-1 vanishes at order m.
    # All arithmetic through the initial state is exact.
    values = []
    for i in range(first, first + len(coeff)):
        x = y = 0
        for u, v in reversed(coeff):
            x, y = x * i + u, y * i + v
        values.append((x, y))
    state = []
    while values:
        state.extend(values[0])
        values = [(x - u, y - v) for (x, y), (u, v) in zip(values[1:], values)]
    return state


def _emit(state, out, limbs, kernel):
    size = 8 * limbs
    if kernel is not None:
        mask = (1 << (64 * limbs)) - 1
        raw = bytearray().join((v & mask).to_bytes(size, "little") for v in state)
        buf = (ct.c_uint64 * (len(state) * limbs)).from_buffer(raw)
        if not kernel(buf, out.ctypes.data, len(out), len(state) // 2, limbs):
            raise Retry("native expansion")
        return
    buf = memoryview(out).cast("B")
    shift = 64 * (limbs - 2)
    for i in range(len(out)):
        for j in range(2):
            offset = 32 * i + 16 * j
            buf[offset : offset + 16] = (state[j] >> shift).to_bytes(16, "little", signed=True)
        for j in range(len(state) - 2):
            state[j] += state[j + 2]


def _expand(n, seeds, f, g, d, w, prec, native, *, wide=False):
    """Emit one branch per seed under the arc hypotheses.

    Caller holds precision_lock at prec bits and has proved a strip of
    index radius n/(20*d), |z| < 2, and contraction on the unit disk.
    Wide branches instead require radius n/5 and |z| < 5 on the strip.
    The accuracy w accounts for the total number of emitted roots.
    """
    rad = n // (40 if wide else 160 * d)
    chunk = 2 * rad + 1
    # Cauchy tail <= (8/7) * sup|z| * 8**(-m).
    m = (w + (5 if wide else 4)) // 3
    # Rounding a state down to its top two limbs uses a 2^-125 mesh.
    limbs = max(2, (w + 10 + (m - 1) * rad.bit_length() + 63) // 64)
    bits = 64 * limbs - 3
    kernel = _kernel() if native else None
    low, high = acb_poly(f), acb_poly(g)
    low, high = (low, low.derivative()), (high, high.derivative())
    storage = np.empty((len(seeds), n, 2, 2), dtype="<u8")
    saved = ctx.cap
    try:
        ctx.cap = m
        for row, root in zip(storage, seeds, strict=True):
            for start in range(0, n, chunk):
                end = min(start + chunk, n)
                center = (start + end - 1) // 2
                omega = root * (acb(2 * center) / n).exp_pi_i()
                z = _center(omega, n, low, high, prec)
                coeff = _polynomial(z, n, f, g, rad, bits, w)
                state = _differences(coeff, start - center)
                _emit(state, row[start:end], limbs, kernel)
    finally:
        ctx.cap = saved
    storage.flags.writeable = False
    points = orbits.Points([], storage, [-125] * len(seeds))
    return points, Report(d, chunk, m, prec, limbs, kernel is not None)


def _attempt(a, tol, native):
    n = len(a) - 1
    b = 1 - frexp(tol)[1]
    w = b + (3 * n.bit_length() + 1) // 2 + 8
    if w > 122 or n > 2**22:
        raise Retry("outside the finite output mesh")
    prec = 2 * w + 96
    with precision_lock, ctx.workprec(prec):
        d, f, g = _edges(a)
        root = (-acb(complex(a[0])) / acb(complex(a[-1]))).root(n)
        if not root.is_finite():
            raise Retry("branch cut")
        points, report = _expand(n, [root], f, g, d, w, prec, native)
    error = ldexp(1.0, -b)
    return UniformResult(
        points, error, error, "local", "roots-arcs", report, uniform=error, proof="arcs"
    )


def solve(a, tolerance=1.0e-10, *, require=False, native=True):
    """Try analytic arcs on two short edges. A miss invokes the proposed method."""
    c, tol = _inputs(a, tolerance)
    try:
        return _attempt(c, tol, native)
    except Retry:
        if require:
            raise
    return proposed.solve(c, tol)
