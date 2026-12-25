"""A simultaneous residual certificate near a regular polygon.

For P(z)=a0+...+an z^n let W^n=-a0/an. Write z at angular slot j as
    W omega^j (1+x/(2n))/(1-x/(2n)).
Cancellation of the two endpoint terms gives an analytic contraction
when sum |ak W^k/a0| over the middle is at most one half. The test
itself can accept other inputs.

The scalar integer implementation below also serves as an independent
model for the optional native fixed-point kernel. Floating-point Newton
steps only propose a point. The proof concerns the exact output and the
integer residual test, including its explicit tail and rounding budget.
"""
from __future__ import annotations

import ctypes as ct
from dataclasses import dataclass
from functools import lru_cache
from math import ldexp
import operator

from flint import acb, arb, ctx
import numpy as np

from five_stage import FiveStageResult
from . import blocks
from .local import Retry, exponent, precision_lock, two
from .trinomial import PhasePoints, _snap


@dataclass(frozen=True)
class RingReport:
    terms: int
    precision: int
    correction_bits: int
    order: int
    kernel: str
    height: float
    residual: float
    corrections: int
    guaranteed: bool
    lanes: int
    reflected: bool


@lru_cache(maxsize=1)
def _native():
    try:
        f = blocks._library().certified_roots_cayley100
        f.argtypes = (ct.c_void_p,) * 7 + (ct.c_size_t,) * 5 + (ct.c_void_p,)
        f.restype = ct.c_int
        return f
    except (AttributeError, OSError):
        return None


def _ratio(a, b):
    # Compute the sign and any exact zero of the imaginary part before
    # taking an interval root on a branch cut. The units cancel exactly.
    u, v = blocks._units(a)
    w, x = blocks._units(b)
    return acb(u * w + v * x, v * w - u * x) / arb(w * w + x * x)


def _weights(n, k, d, q):
    """Floor 2**q times the coefficients of (1+t)^k(1-t)^(n-k), t=x/(2n)."""
    a, b = 0, 1
    scale = 1
    row = []
    for l in range(d + 1):
        row.append((b << q) // scale)
        a, b = b, ((2 * k - n) * b - (n - l + 1) * a) // (l + 1)
        scale *= 2 * n
    return row


def _order(n, bits):
    # Tail <= 6/(2^(d+1) (d+1)!) for |x| <= 1. There is no tail at n.
    target = 6 << (bits + 10)
    d, den = 0, 2
    while d < n and den < target:
        d += 1
        den *= 2 * (d + 1)
    return d


def _prepare(row, indices, n, bits, p, q):
    ratio = -_ratio(row[0], row[-1])
    reflect = 0
    if ratio.imag.is_zero() and not any(complex(row[k]).imag for k in (0, -1, *indices)):
        if ratio.real > 0:
            W = acb(ratio.real.root(n))
            reflect = 1
        else:
            s, c = (arb(1) / n).sin_cos_pi()
            W = acb(c, s) * (-ratio.real).root(n)
            reflect = 2
    else:
        W = ratio.root(n)
    if not W.is_finite() or not W.abs_lower() > 0:
        raise Retry("indeterminate polygon base")
    scale = exponent(W.abs_upper())
    Z = W * two(-scale)
    if not (Z.abs_lower() >= arb("0.25") and Z.abs_upper() <= 1):
        raise Retry("unreliable polygon scale")
    anchor = _snap(Z, p)
    weights = [_ratio(row[i], row[0]) * (W ** int(i)) for i in indices]
    if not all(c.is_finite() for c in weights):
        raise Retry("indeterminate scaled coefficients")
    h = sum((c.abs_upper() for c in weights), arb(0))
    if h > 1:
        return None
    if not h <= 1:
        raise Retry("uncertain polygon height")
    d = _order(n, bits)
    # The negative and positive endpoints are aligned in the scaled
    # chart. Subtract the integer rows *after* applying their floors.
    first = _weights(n, 0, d, q)
    last = _weights(n, n, d, q)
    base = [a - b for a, b in zip(first, last)]
    factors = [_weights(n, int(k), d, q) for k in indices]
    seeds = [_snap(z, q) for z in weights]
    rotations = []
    for j in range((n - 1).bit_length()):
        s, c = (two(j + 1) / n).sin_cos_pi()
        rotations.append(_snap(acb(c, s), p))
    return scale, anchor, h, d, base, factors, seeds, rotations, reflect


def _model(n, j, indices, omega, p, q, base, factors, seeds, mul):
    c = []
    for k, b in zip(indices, seeds):
        u, v = omega[(int(k) * j) % n]
        phase = (u >> (p - q), v >> (p - q))
        c.append(blocks._step(phase, b, q, mul))
    return [
        (
            a + (sum(mul(z[0], s[l]) for z, s in zip(c, factors)) >> q),
            sum(mul(z[1], s[l]) for z, s in zip(c, factors)) >> q,
        )
        for l, a in enumerate(base)
    ]


def _evaluate(row, x, q, mul):
    u = row[-1]
    for a, b in reversed(row[:-1]):
        r, s = blocks._step(u, x, q, mul)
        u = (r + a, s + b)
    return u


def _correct(row, q, bits, mul):
    """Certify an integer correction by contraction without Newton."""
    x = (0, 0)
    max_l1 = 1 << (q - bits - 5)
    for count in range(2 * (bits + 12)):
        if x[0] * x[0] + x[1] * x[1] > (31 << (q - 5)) ** 2:
            break
        r, s = _evaluate(row, x, q, mul)
        norm = abs(r) + abs(s)
        if norm <= max_l1:
            return x, norm, count
        x = (x[0] + r, x[1] + s)
    raise Retry("circle residual budget")


def _compose(n, w, phase, x, p, q, mul, reciprocal):
    """Convert the Cayley correction with only one long reciprocal per row."""
    a, b = x
    u, v = (1 << q) - a // (2 * n), -(b // (2 * n))
    den = (u * u + v * v) >> q
    # The quotient of two q-bit numbers is kept on the q-bit grid.
    h = (a * u + b * v) >> q
    k = (b * u - a * v) >> q
    sr = (h << q) // den
    si = (k << q) // den
    y = ((1 << p) + (mul(sr, reciprocal) >> q), mul(si, reciprocal) >> q)
    return blocks._step(blocks._step(w, phase, p, mul), y, p, mul)


def _portable(n, indices, anchor, omega, p, q, bits, base, factors, seeds, table):
    mul = blocks._table_mult(n.bit_length()) if table else operator.mul
    reciprocal = (1 << p) // n
    points = []
    worst = steps = 0
    for j in range(n):
        row = _model(n, j, indices, omega, p, q, base, factors, seeds, mul)
        x, err, count = _correct(row, q, bits, mul)
        points.append(_compose(n, anchor, omega[j], x, p, q, mul, reciprocal))
        worst = max(worst, err)
        steps = max(steps, count)
    return points, worst, steps


def _fast(f, n, indices, anchor, omega, bits, base, factors, seeds, reflect):
    out = np.empty((n, 4), np.int64)
    a = blocks._digits([anchor])
    powers = np.ascontiguousarray(indices, np.int64)
    c = np.ascontiguousarray(seeds, np.int64)
    b = np.ascontiguousarray(base, np.int64)
    rows = np.ascontiguousarray(np.asarray(factors, np.int64).T)
    report = np.empty(2, np.int64)
    arrays = (out, a, omega, powers, c, b, rows)
    lanes = f(
        *(x.ctypes.data for x in arrays),
        n,
        len(indices),
        len(base) - 1,
        bits,
        reflect,
        report.ctypes.data,
    )
    if not lanes:
        raise Retry("native circle residual budget")
    return out, int(report[0]), int(report[1]), lanes


def attempt(c, bits, *, table=False, native=True, limit=None):
    if len(c) < 3:
        return None
    # Most full rows can be ruled out by inspecting just a short prefix.
    if limit is not None and np.count_nonzero(c[: limit + 3]) > limit + 2:
        return None
    ix = np.flatnonzero(c)
    if len(ix) < 2 or (limit is not None and len(ix) > limit + 2):
        return None
    offset = int(ix[0])
    a = c[offset:]
    n = len(a) - 1
    if n < 2:
        return None
    indices = ix[1:-1] - offset
    count = len(indices)
    t = n.bit_length()
    q = max(60, bits + 18 + (count + 1).bit_length())
    p = max(100, q + 6 + t.bit_length(), bits + t + t.bit_length() + 18)
    table = table or t > 32
    fast = _native() if native and not table and q == 60 and p == 100 and count <= 128 else None
    lib = blocks._native() if fast else None
    with precision_lock:
        for guard in (72, 256, 2048, 8192):
            try:
                with ctx.workprec(p + 2 * t + guard):
                    pre = _prepare(a, indices, n, bits, p, q)
                break
            except Retry:
                if guard == 8192:
                    raise
    if pre is None:
        return None
    scale, w, h, d, base, factors, seeds, rotations, reflect = pre
    rows, _, kind = blocks._spread([(1 << p, 0)], rotations, [0], n, p, lib, table)
    if fast and kind == "native100":
        coords, worst, steps, lanes = _fast(
            fast, n, indices, w, rows[0], bits, base, factors, seeds, reflect
        )
        scales = np.full(n, scale, np.int32)
    else:
        lanes, reflect = 1, 0
        coords, worst, steps = _portable(
            n, indices, w, rows[0], p, q, bits, base, factors, seeds, table
        )
        scales = [scale] * n
    # Report the requested precision conservatively, including subnormals.
    eps = ldexp(1.0, -bits)
    report = RingReport(
        count,
        p,
        q,
        d,
        kind,
        float(h),
        float(arb((worst, -q))),
        steps,
        bool(h <= arb("0.5")),
        lanes,
        bool(reflect),
    )
    points = PhasePoints(offset, coords, scales, p)
    return FiveStageResult(points, eps, eps, "local", "roots-ring", report)
