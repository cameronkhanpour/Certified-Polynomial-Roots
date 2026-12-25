"""Additive expansion for exact products g(X) h(X**s)/g_r, deg g < s.

A stride is optional. Rejection on a non-product or an inconclusive seed
returns to the proposed method unless require=True.
"""
from __future__ import annotations

import ctypes as ct
import sys
from collections.abc import Sequence
from dataclasses import dataclass
from functools import lru_cache
from math import comb, frexp, isqrt, ldexp
from operator import index
from pathlib import Path

import numpy as np
from flint import acb, arb, ctx

from recovery import LIBEXT
from select_roots import _inputs, solve_select
from uniform_roots import UniformResult
from . import proposed
from .split import blocks
from .split.blocks import _units, _times
from .split.charts import fixed, lift
from .split.local import Retry, exponent, precision_lock, two
from .split.structure import exact_width


@dataclass(frozen=True)
class Plan:
    width: int
    chunk: int
    orders: int
    accuracy: int
    fraction: int

    @property
    def chunks(self):
        return (self.width + self.chunk - 1) // self.chunk


@dataclass(frozen=True)
class Report:
    plan: Plan
    degrees: tuple[int, int]
    compressed: tuple[float, float]
    native: bool
    expansion: str

    @property
    def scalar_additions(self):
        """Exact real additions in the recurrence, excluding seed preparation."""
        if self.expansion == "binary":
            return 0
        p = self.plan
        return 2 * self.degrees[1] * (p.width - p.chunks) * (p.orders - 1)


def plan(n, s, b):
    """Choose the first order with 3*(7*(L-1)/s)**d/d! <= 2**(-W).

    At d=L there is no omitted term. All inequalities here are integer.
    """
    n, s, b = map(index, (n, s, b))
    if not 2 <= s <= n or b < 1:
        raise ValueError("invalid degree, stride or precision")
    chunk = min(isqrt(s), s // 8 + 1)
    w = b + (3 * n.bit_length() + 1) // 2 + 10
    while True:
        num, den = 3 << w, 1
        mass = 0
        for d in range(1, chunk + 1):
            mass += comb(chunk - 1, d - 1)
            num *= 7 * (chunk - 1)
            den *= d * s
            if num <= den or d == chunk:
                break
        # At most 16 ulps of seed error per chunk including previous jumps.
        chunks = (s + chunk - 1) // chunk
        bits = w + (mass - 1).bit_length() + 4 + (chunks - 1).bit_length()
        if bits <= 120 or chunk == 1 or n > 2**22:
            return Plan(s, chunk, d, w, max(bits, 120))
        # Finite tuning for the native mesh. Do not shrink asymptotic chunks.
        chunk //= 2


@lru_cache(maxsize=1)
def _kernel():
    if sys.byteorder != "little":
        return None
    path = Path(__file__).resolve().parents[2] / "build" / ("certified_roots_orbits." + LIBEXT)
    try:
        fn = ct.CDLL(str(path)).certified_roots_orbit_expand
    except (OSError, AttributeError):
        return None
    fn.argtypes = [ct.c_void_p] * 3 + [ct.c_size_t] * 4
    fn.restype = ct.c_int
    return fn


class Points(Sequence):
    """One explicit pair of integers per root. No recurrence during decoding."""

    def __init__(self, first, storage, shifts):
        self.first, self.storage, self.shifts = first, storage, shifts

    def __len__(self):
        return len(self.first) + self.storage.shape[0] * self.storage.shape[1]

    def __getitem__(self, key):
        if isinstance(key, slice):
            return [self[i] for i in range(*key.indices(len(self)))]
        i = index(key)
        if i < 0:
            i += len(self)
        if not 0 <= i < len(self):
            raise IndexError(key)
        if i < len(self.first):
            return self.first[i]
        j, k = divmod(i - len(self.first), self.storage.shape[1])
        re, im = self.storage[j, k]
        return acb(
            arb((int.from_bytes(re, "little", signed=True), self.shifts[j])),
            arb((int.from_bytes(im, "little", signed=True), self.shifts[j])),
        )


def _product(a, b, p):
    x, y = a
    u, v = b
    return (x * u >> p) - (y * v >> p), (x * v >> p) + (y * u >> p)


def _expand(bases, constants, storage, p):
    """Arbitrary-precision reference with the same floors as the C build."""
    size = storage.shape[-1] * 8
    out = memoryview(storage).cast("B")
    offset = 0
    for base in bases:
        for start in range(0, p.width, p.chunk):
            if start:
                base = _product(base, constants[0], p.fraction)
            state = [_product(base, w, p.fraction) for w in constants[1:]]
            for i in range(min(p.width - start, p.chunk)):
                if i:
                    for j in range(p.orders - 1):
                        x, y = state[j]
                        u, v = state[j + 1]
                        state[j] = x + u, y + v
                for x in state[0]:
                    out[offset : offset + size] = x.to_bytes(size, "little", signed=True)
                    offset += size


def _emit(first, top, p, kernel):
    limbs = (p.fraction + 3 + 63) // 64
    storage = np.empty((len(top), p.width, 2, limbs), dtype="<u8")
    shifts, bases = [], []
    with precision_lock, ctx.workprec(p.fraction + 80 + p.width.bit_length()):

        def snap(value):
            if not value.is_finite():
                raise Retry("inconclusive seed")
            point = fixed(value, p.fraction)
            if not (value - lift(point, p.fraction)).abs_upper() <= two(1 - p.fraction):
                raise Retry("insufficient seed precision")
            return point

        step = (acb(2) / p.width).exp_pi_i() - 1
        constants = [snap((acb(2 * p.chunk) / p.width).exp_pi_i())]
        power = acb(1)
        for _ in range(p.orders):
            constants.append(snap(power))
            power *= step
        for z in top:
            if not (z.is_exact() and z.is_finite()) or z.is_zero():
                raise Retry("unusable compressed root")
            base = z.root(p.width)
            if not base.is_finite():
                raise Retry("nonfinite root anchor")
            e = exponent(base.abs_upper())
            v = base * two(-e)
            if not (v.abs_lower() >= arb("0.25") and v.abs_upper() <= 1):
                raise Retry("normalization inconclusive")
            shifts.append(e - p.fraction)
            bases.append(snap(v))
    if kernel is None:
        _expand(bases, constants, storage, p)
    else:

        def raw(seq):
            return b"".join(x.to_bytes(16, "little", signed=True) for z in seq for x in z)

        ok = kernel(
            raw(bases), raw(constants), storage.ctypes.data, len(bases), p.width, p.chunk, p.orders
        )
        if not ok:
            raise Retry("native orbit bounds")
    storage.flags.writeable = False
    return Points(first, storage, shifts)


def _check(c, s):
    """Exact cross-product screen with a vectorized small-integer case."""
    n = len(c) - 1
    r = n % s
    if not c[r]:
        raise Retry("zero pivot")
    g, h = c[: r + 1], c[r::s]
    if not r:
        if np.count_nonzero(c) != np.count_nonzero(h):
            raise Retry("off-stride coefficient")
        return g, h
    body = c[: n - r].reshape(-1, s)
    if np.any(body[:, r + 1 :]):
        raise Retry("nonzero gap")
    # Each component product is an exact integer <= 2**50. Sums fit too.
    fields = c.view(np.float64)
    if np.max(np.abs(fields)) <= 2.0**25 and np.array_equal(fields, np.trunc(fields)):
        if not np.array_equal(body[:, : r + 1] * c[r], h[:-1, None] * g):
            raise Retry("inexact product")
        if not np.array_equal(c[n - r :] * c[r], g * h[-1]):
            raise Retry("inexact last block")
        return g, h
    pivot = _units(c[r])
    low = list(map(_units, g))
    for j, v in enumerate(h):
        top = _units(v)
        for i, w in enumerate(low):
            if _times(_units(c[j * s + i]), pivot) != _times(w, top):
                raise Retry("inexact product")
    return g, h


def _guess(c):
    n = len(c) - 1
    if c[1] == 0:
        nz = np.flatnonzero(c[1:]) + 1
        s = int(np.gcd.reduce(nz))
        if s >= 2:
            return s
    side = isqrt(n + 1)
    if side * side == n + 1 and c[side - 1]:
        return side
    s = exact_width(c, 2, _units, _times)
    if not s:
        raise Retry("no exact width")
    return s


def _lift_factors(n, s, b, first, top, native, expansion):
    """Lift a common pair of compressed solutions at the global target W."""
    p = plan(n, s, b)
    kernel = _kernel() if native and p.fraction == 120 and p.orders <= 64 else None
    # On these small widths the existing binary rotations save time. Each
    # normalized path loses at most 2+7*T units, so the same W applies.
    use_binary = (
        expansion == "auto"
        and s <= 1024
        and n <= 2**22
        and p.accuracy + (2 + 7 * n.bit_length()).bit_length() <= 100
    )
    if use_binary:
        lib = blocks._native() if native else None
        coords, scales, kind = blocks._lift(top, s, 100, lib, False)
        if kind == "native100":
            coords.flags.writeable = False
        roots = blocks.Points(first, coords, scales, 100)
        engine, accelerated = "binary", kind == "native100"
    else:
        roots = _emit(first, top, p, kernel)
        engine, accelerated = "additive", kernel is not None
    if len(roots) != n:
        raise Retry("incomplete lift")
    return roots, p, engine, accelerated


def _try(c, tol, stride, native, expansion):
    n = len(c) - 1
    if n < 2 or not c[0]:
        raise Retry("need nonzero endpoints and degree at least two")
    s = _guess(c) if stride is None else stride
    try:
        g, h = _check(c, s)
    except Retry:
        if stride is not None:
            raise
        other = exact_width(c, 2, _units, _times, skip=s)
        if not other:
            raise
        s = other
        g, h = _check(c, s)
    b = 1 - frexp(tol)[1]
    if b + 3 > 1074:
        raise Retry("compressed budget beyond binary64")
    eps = ldexp(1.0, -b - 3)
    a = solve_select(g, eps, uniform=True)
    y = solve_select(h, eps, uniform=True)
    if not (0 <= a.uniform <= eps and 0 <= y.uniform <= eps):
        raise Retry("inconclusive factor bounds")
    roots, p, engine, accelerated = _lift_factors(
        n, s, b, a.dyadic_roots(), y.dyadic_roots(), native, expansion
    )
    report = Report(p, (len(g) - 1, len(h) - 1), (a.uniform, y.uniform), accelerated, engine)
    bound = ldexp(1.0, -b - 1)
    return UniformResult(
        roots, bound, bound, "local", "roots-orbits", report, uniform=bound, proof="tensor"
    )


def solve(a, tolerance=1e-10, *, stride=None, require=False, native=True, expansion="additive"):
    """Try the exact tensor class and use the proposed method on a miss.

    A supplied stride avoids discovery. require=True isolates the new path
    and raises Retry on a miss. expansion="auto" permits the 100-bit binary
    rotations on small finite strides when the displacement budget permits.
    """
    if expansion not in ("additive", "auto"):
        raise ValueError("expected additive or auto expansion")
    c, tol = _inputs(a, tolerance)
    if stride is not None:
        stride = index(stride)
        if not 2 <= stride < len(c):
            raise ValueError("expected 2 <= stride <= degree")
    try:
        return _try(c, tol, stride, native, expansion)
    except Retry:
        if require:
            raise
    return proposed.solve(c, tol)
