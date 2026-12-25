"""Linear-work certified lifting for proportional blocks and compositions.

The input is always checked against the proposed structure. A miss has no
bearing on the certification of the subsequent unstructured solve.
"""
from __future__ import annotations

from collections.abc import Sequence
import ctypes as ct
from dataclasses import dataclass
from functools import lru_cache
from math import frexp, isqrt, ldexp
from pathlib import Path
import operator

import numpy as np
from flint import acb, arb, ctx

from five_stage import FiveStageResult
from recovery import LIBEXT
from select_roots import solve_select
from .charts import fixed, lift
from . import energy
from .structure import exact_width, sparse_width
from .local import precision_lock, two, exponent, Retry


@dataclass(frozen=True)
class BlockReport:
    stride: int
    small_degrees: tuple[int, int]
    precision: int
    kernel: str
    compressed_bounds: tuple


class Points(Sequence):
    """An explicit dyadic array. Every output has its own two integer components.

    Native rows store four integers per point, two base-2^50 digits per
    coordinate. The binary exponent is shared within that row. Iteration
    converts the stored exact values to python-flint's acb type.
    """

    def __init__(self, first, coords, scales, p):
        self.first = first
        self.coords = coords
        self.scales = scales
        self.p = p
        self.width = len(coords[0])

    def __len__(self):
        return len(self.first) + len(self.coords) * self.width

    def __getitem__(self, i):
        if isinstance(i, slice):
            return [self[t] for t in range(*i.indices(len(self)))]
        i = operator.index(i)
        if i < 0:
            i += len(self)
        if not 0 <= i < len(self):
            raise IndexError("point index out of range")
        if i < len(self.first):
            return self.first[i]
        row, col = divmod(i - len(self.first), self.width)
        z = self.coords[row][col]
        if len(z) == 4:
            a, b, c, d = map(int, z)
            z = (a << 50) + b, (c << 50) + d
        return lift(z, self.p - self.scales[row])


@lru_cache(maxsize=1)
def _library():
    target = Path(__file__).resolve().parents[3] / "build" / ("certified_roots_lift." + LIBEXT)
    try:
        return ct.CDLL(str(target))
    except OSError:
        return None


@lru_cache(maxsize=1)
def _native():
    try:
        lib = _library()
        rank = lib.certified_roots_rank_one
        rank.argtypes = (ct.c_void_p, ct.c_size_t, ct.c_size_t, ct.c_int)
        rank.restype = ct.c_int
        emit = lib.certified_roots_lift100
        emit.argtypes = (ct.c_void_p, ct.c_void_p, ct.c_void_p, ct.c_size_t, ct.c_size_t)
        emit.restype = ct.c_int
        return rank, emit
    except (OSError, AttributeError):
        return None


def _size(z):
    z = complex(z)
    return frexp(max(abs(z.real), abs(z.imag)))[1] - 1


def _units(z):
    def scaled(x):
        m, q = x.as_integer_ratio()
        return m << (1075 - q.bit_length())

    z = complex(z)
    return scaled(z.real), scaled(z.imag)


def _times(u, v):
    x, y = u
    a, b = v
    return x * a - y * b, x * b + y * a


def _exact_screen(c, s, limit):
    """Check a_ij g_last - g_i h_j in units of 2^-2148."""
    m = 2148 + limit
    tol = 0 if m < 0 else 1 << (2 * m)
    g = _units(c[s - 1])
    for j in range(s, len(c), s):
        h = _units(c[j + s - 1])
        for i in range(s - 1):
            x, y = _times(_units(c[j + i]), g)
            u, v = _times(_units(c[i]), h)
            if (x - u) ** 2 + (y - v) ** 2 > tol:
                return False
    return True


def _loss(c):
    # If q entries exceed the endpoint scale in either component, the
    # Euclidean denominator is at least sqrt(q) times that scale.
    floor = ldexp(1.0, min(_size(c[0]), _size(c[-1])))
    q = int(np.count_nonzero((np.abs(c.real) >= floor) | (np.abs(c.imag) >= floor)))
    return (((len(c) - 1) // max(q, 1)).bit_length() + 1) // 2


def _rank_one(c, s, limit, native):
    if not c[s - 1]:
        return False
    v = _size(c[s - 1]) + limit
    # An exact comparison at one off-diagonal entry usually rejects an
    # unstructured dense row before any full copy or second scan.
    x, y = _times(_units(c[s]), _units(c[s - 1]))
    u, w = _times(_units(c[0]), _units(c[2 * s - 1]))
    m = 2148 + v
    if (x - u) ** 2 + (y - w) ** 2 > (0 if m < 0 else 1 << (2 * m)):
        return False
    v -= _loss(c)
    if native:
        a = np.ascontiguousarray(c, dtype=np.complex128)
        if native[0](a.ctypes.data, len(c), s, v):
            return True
    # Even exact structure may exceed the fast kernel's exponent range.
    return _exact_screen(c, s, v)


def _sparse(c, s, limit):
    off = c[:-1].reshape((-1, s))[:, 1:]
    x = ldexp(1.0, limit - 1)
    # Use component tests to avoid a rounded norm at the decision boundary.
    return bool((np.abs(off.real) <= x).all() and (np.abs(off.imag) <= x).all())


def _balanced_width(length, small):
    for s in range(isqrt(length), max(2, small) - 1, -1):
        if not length % s:
            return s
    return None


def _gapped(c, s, r, limit):
    """Allow a short factor ending before the end of a block.

    The last block stops at r. Positions r+1 through s-1 of earlier
    blocks are modeled by zero. Check the complete row in exact units.
    """
    if not c[r]:
        return False
    u = _units(c[r])
    v = _size(c[r]) + limit - _loss(c)
    m = 2148 + v
    tol = 0 if m < 0 else 1 << (2 * m)
    for start in range(0, len(c), s):
        row = _units(c[start + r])
        # Zero gaps meet every nonnegative tolerance. Skip their scalar
        # integer conversions, retaining the exact screen on a nonzero gap.
        end = min(s, len(c) - start)
        if end > r + 1 and not np.any(c[start + r + 1 : start + end]):
            end = r + 1
        for i in range(end):
            if i == r or (not start and i < r):
                continue
            x, y = _times(_units(c[start + i]), u)
            a, b = _times(_units(c[i]), row) if i < r else (0, 0)
            if (x - a) ** 2 + (y - b) ** 2 > tol:
                return False
    return True


def _shape(c, bits, stride, native):
    n = len(c) - 1
    t = n.bit_length()
    if n < 2 or not c[0]:
        return None
    limit = min(_size(c[0]), _size(c[-1])) - bits - 4
    s = stride or _balanced_width(n + 1, t)
    if s and (n + 1) % s == 0 and min(s, (n + 1) // s) >= t and _rank_one(c, s, limit, native):
        return c[:s], c[s - 1 :: s], s
    if stride is not None:
        r = n % stride
        if r and t <= stride <= n and r * t <= n and _gapped(c, stride, r, limit):
            return c[: r + 1], c[r::stride], stride
    elif n + 1 >= t * t:
        other = exact_width(c, t, _units, _times, skip=s)
        if other and _rank_one(c, other, limit, native):
            return c[:other], c[other - 1 :: other], other
    limit -= (t + 1) // 2
    if c[1] and _size(c[1]) > limit:
        return None
    s = stride or sparse_width(c, ldexp(1.0, limit - 1), t)
    if s and n % s == 0 and s >= t and _sparse(c, s, limit):
        return None, c[::s], s
    return None


def _digits(values):
    mask = (1 << 50) - 1
    return np.asarray([(x >> 50, x & mask, y >> 50, y & mask) for x, y in values], dtype=np.int64)


def _step(u, w, bits, mul):
    x, y = u
    a, b = w
    return (mul(x, a) >> bits) - (mul(y, b) >> bits), (mul(x, b) >> bits) + (mul(y, a) >> bits)


def _table_mult(t):
    """Word products using short precomputed chunks for the indexed bit model."""
    h = max(2, t // 3)
    base = 1 << h
    table = [[0] * base for _ in range(base)]
    for i in range(base):
        for j in range(1, base):
            table[i][j] = table[i][j - 1] + i

    def mul(x, y):
        sign = 1 if (x < 0) == (y < 0) else -1
        x, y = abs(x), abs(y)
        out = 0
        i = 0
        while x:
            a = table[x & (base - 1)]
            j = i
            z = y
            while z:
                out += a[z & (base - 1)] << j
                z >>= h
                j += h
            i += h
            x >>= h
        return sign * out

    return mul


def _lift(roots, s, p, native, table):
    """Spread one base per polygon with an independent phase for each binary place."""
    bases = []
    steps = []
    scales = []
    with precision_lock, ctx.workprec(p + 64 + s.bit_length()):

        def snap(z):
            if not z.is_finite():
                raise Retry("indeterminate direction")
            v = fixed(z, p)
            if not (z - lift(v, p)).abs_upper() <= two(1 - p):
                raise Retry("insufficient fixed-point accuracy")
            return v

        for z in roots:
            if not z.is_exact() or not z.is_finite() or z.is_zero():
                raise Retry("invalid compressed point")
            r = z.root(s)
            if not r.is_finite():
                raise Retry("nonfinite polygon radius")
            e = exponent(r.abs_upper())
            v = r * two(-e)
            if not (v.abs_lower() >= arb("0.25") and v.abs_upper() <= 1):
                raise Retry("failed to normalize polygon radius")
            bases.append(snap(v))
            scales.append(e)
        for i in range((s - 1).bit_length()):
            sin, cos = (two(i + 1) / s).sin_cos_pi()
            steps.append(snap(acb(cos, sin)))
    return _spread(bases, steps, scales, s, p, native, table)


def _spread(bases, steps, scales, s, p, native, table):
    """Apply the binary rotation recurrence to normalized anchors."""
    if native and p == 100 and not table:
        a = _digits(bases)
        w = _digits(steps)
        out = np.empty((len(bases), s, 4), dtype=np.int64)
        if not native[1](a.ctypes.data, w.ctypes.data, out.ctypes.data, len(bases), s):
            raise Retry("fixed-point lift range")
        return out, scales, "native100"
    # Beyond the fixed native range use the same recurrence at growing precision.
    length = (s * len(bases)).bit_length()
    # Fixed finite sizes use the built-in product. The unbounded schedule
    # shares a chunk table across every row of this lift.
    table = table or length > 32
    mul = _table_mult(length) if table else operator.mul
    rows = []
    for x in bases:
        row = [x]
        for w in steps:
            row.extend([_step(z, w, p, mul) for z in row[: s - len(row)]])
        rows.append(row)
    return rows, scales, ("table" if table else "integer")


def _base(c, bits):
    if c is None:
        return [], (0.0, 0.0)
    if bits <= 1074:
        ans = solve_select(c, ldexp(1.0, -bits))
    else:
        from .recovery import recover

        ans = recover(c, bits)
    goal = ldexp(1.0, -bits) if bits <= 1074 else two(-bits)
    if not (
        len(ans.roots) == len(c) - 1 and 0 <= ans.normwise <= goal and 0 <= ans.envelope <= goal
    ):
        raise Retry("unsuccessful compressed solve")
    return ans.dyadic_roots(), (ans.normwise, ans.envelope)


def attempt(c, bits, *, stride=None, table=False, native=True):
    """Try the linear subclass on validated finite, ascending coefficients."""
    if stride is not None:
        stride = operator.index(stride)
        if stride < 2:
            raise ValueError("block width must be at least two")
    lib = _native() if native else None
    offset = 0 if c[0] else int(np.argmax(c != 0))
    c = c[offset:]
    shape = _shape(c, bits, stride, lib)
    if shape is None:
        return None
    g, h, s = shape
    t = (len(c) - 1).bit_length()
    first, bg = _base(g, bits + 4)
    top, bh = _base(h, bits + 4)
    # Each normalized direction and anchor is within 2 ulps. Each step
    # incurs <3 ulps of truncation and <4 from the direction. At most
    # t steps on one path. Normalized radius at least one quarter.
    p = max(100, bits + energy.reserve(len(c) - 1) + 5 + (4 * (2 + 8 * t)).bit_length())
    coords, scales, kind = _lift(top, s, p, lib, table)
    points = Points([acb(0)] * offset + first, coords, scales, p)
    if len(points) != len(c) - 1 + offset:
        raise Retry("incomplete block product")
    report = BlockReport(s, (len(first), len(top)), p, kind, (bg, bh))
    eps = ldexp(1.0, -bits)
    return FiveStageResult(points, eps, eps, "local", "roots-block", report)
