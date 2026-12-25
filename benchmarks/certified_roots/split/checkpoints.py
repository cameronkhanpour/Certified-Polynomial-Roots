"""Exact finite reference for checkpoint calculations.

The transform uses exact integer matching layers, an exact diagonal
factorization, low residues and deterministic nearest lifts. Small sizes
use Givens layers, dense local matrices and ordinary integer arithmetic.
The block choices and cost of this reference differ from the asymptotic
tensor programs. It is intended for algebra and accuracy checks.
"""
from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from math import gcd, prod
from operator import index
from typing import TYPE_CHECKING

from flint import acb, arb, ctx
import numpy as np

from .balance import Angular, _row
from .local import Retry, precision_lock, two


if TYPE_CHECKING:
    from .carries import Profile as CarryProfile

Z = tuple[int, int]
Matrix = tuple[tuple[Z, ...], ...]
ZERO = (0, 0)
ONE = (1, 0)


def _add(x, y):
    return x[0] + y[0], x[1] + y[1]


def _sub(x, y):
    return x[0] - y[0], x[1] - y[1]


def _mul(x, y):
    return x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0]


def _shift(x, b):
    return x[0] << b, x[1] << b


def _round(x, b):
    if b <= 0:
        return _shift(x, -b)
    c = 1 << (b - 1)
    return (x[0] + c) >> b, (x[1] + c) >> b


def _mask(x, mask):
    return x[0] & mask, x[1] & mask


def _exact_div(x, b):
    if (x[0] | x[1]) & ((1 << b) - 1):
        raise ArithmeticError("inexact power-of-two division")
    return x[0] >> b, x[1] >> b


def _dot(a, x):
    s = t = 0
    for (j, k), (u, v) in zip(a, x, strict=True):
        s += j * u - k * v
        t += j * v + k * u
    return s, t


def _identity(n):
    return tuple(tuple(ONE if i == j else ZERO for j in range(n)) for i in range(n))


def _rows(rows):
    return tuple(tuple(r) for r in rows)


def _multiply(a, b):
    v = _rows(zip(*b, strict=True))
    return tuple(tuple(_dot(row, col) for col in v) for row in a)


def _unit(x):
    return bool((x[0] ^ x[1]) & 1)


def _inverse(a, bits):
    """Invert in Gaussian integers modulo a power of two."""
    n = len(a)
    modulus = 1 << bits
    mask = modulus - 1
    t = [list(row + v) for row, v in zip(a, _identity(n), strict=True)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if _unit(t[i][j])), None)
        if pivot is None:
            raise ArithmeticError("singular red block")
        t[j], t[pivot] = t[pivot], t[j]
        x, y = t[j][j]
        f = pow(x * x + y * y, -1, modulus)
        inv = x * f & mask, -y * f & mask
        t[j] = [_mask(_mul(u, inv), mask) for u in t[j]]
        for i in range(n):
            if i == j:
                continue
            v = t[i][j]
            t[i] = [_mask(_sub(u, _mul(w, v)), mask) for u, w in zip(t[i], t[j], strict=True)]
    return _rows(r[n:] for r in t)


def _factors(c, h):
    """A finite representative of the red-to-blue shear.

    Taking X modulo 2**(2*h) changes Q but preserves its integrality.
    This directly tests the divisibility without formal polynomials.
    Even wires are red and odd wires are blue.
    """
    n = len(c)
    mask = (1 << (2 * h)) - 1
    a = _rows(row[::2] for row in c[::2])
    g = _rows(row[::2] for row in c[1::2])
    v = _multiply(g, _inverse(a, 2 * h))
    x = _rows([_mask(z, mask) for z in r] for r in v)
    p = [list(row) for row in _identity(n)]
    q = list(c)
    lower = _multiply(x, c[::2])
    for i in range(n // 2):
        p[2 * i + 1][::2] = x[i]
        q[2 * i + 1] = tuple(
            _exact_div(_sub(y, z), 2 * h) for y, z in zip(c[2 * i + 1], lower[i], strict=True)
        )
    return _rows(p), _rows(q)


def _pair(cm, a, b, c, d, bits):
    """Four alternating shears with fixed odd/even numerator parities."""
    s = 1 if abs(c - d) >= abs(c + d) else -1
    k = c - s * d
    if abs(k) < cm.mpf("0.5"):
        raise ArithmeticError("unresolved unitary pivot")
    v = ((a - s * b - 1) / k, k, (d - 1) / k, s)

    def quant(z):
        x = cm.mpc(z) * (1 << (bits - 1))
        return 2 * int(cm.floor(x.real)) + 1, 2 * int(cm.nint(x.imag))

    alpha, beta, gamma, delta = map(quant, v)
    m = 1 << bits
    # Unnormalized U(alpha) L(beta) U(gamma) L(delta).
    x = _add((m * m, 0), _mul(alpha, beta))
    y = _add((m * m, 0), _mul(gamma, delta))
    p = _add(_mul(x, (m * m, 0)), _mul(_add(_mul(x, gamma), _shift(alpha, 2 * bits)), delta))
    q = _shift(_add(_mul(x, gamma), _shift(alpha, 2 * bits)), bits)
    r = _shift(_add(_mul(y, beta), _shift(delta, 2 * bits)), bits)
    t = _shift(_add(_mul(beta, gamma), (m * m, 0)), 2 * bits)
    if _sub(_mul(p, t), _mul(q, r)) != (1 << (8 * bits), 0):
        raise ArithmeticError("pair determinant")
    if not _unit(p) or any((u | v) & 1 for u, v in (q, r, t)):
        raise ArithmeticError("pair parity")
    return p, q, r, t


def _givens(cm, m, n):
    """Adjacent QR rotations for a small padded DFT. Stagger the columns.

    Every matching crosses the same fixed even/odd coloring. These are
    test-size layers, without the shallow borrowed-workspace construction.
    """
    f = cm.sqrt(m)
    u = [
        [cm.expjpi(cm.mpf(2 * i * j) / m) / f if i < m and j < m else int(i == j) for j in range(n)]
        for i in range(n)
    ]
    ops = []
    for t in range(2 * m - 3):
        current = []
        for j in range(m - 1):
            r = m - 1 + 2 * j - t
            if not j < r < m:
                continue
            a, b = u[r - 1][j], u[r][j]
            norm = cm.sqrt(abs(a) ** 2 + abs(b) ** 2)
            if norm < cm.eps ** cm.mpf("0.5"):
                continue
            a, b = a / norm, b / norm
            left, right = u[r - 1], u[r]
            u[r - 1] = [a.conjugate() * x + b.conjugate() * y for x, y in zip(left, right)]
            u[r] = [-b * x + a * y for x, y in zip(left, right)]
            # Adjoint of the elimination, in the original row order.
            current.append((r - 1, r, a, -b.conjugate(), b, a.conjugate()))
        ops.append(current)
    phase = [u[j][j] / abs(u[j][j]) for j in range(n)]
    scalar = cm.expj(sum(map(cm.arg, phase)) / n)
    partial = cm.mpc(1)
    diag = [[], []]
    for j in range(n - 1):
        partial *= phase[j] / scalar
        diag[j % 2].append((j, j + 1, partial, 0, 0, partial.conjugate()))
    return scalar, diag + ops[::-1]


@dataclass(frozen=True)
class Block:
    axis: int
    width: int
    scale: int
    scalar: Z
    scalar_scale: int
    c: Matrix
    p: Matrix
    q: Matrix


@lru_cache(maxsize=24)
def block(axis, bits, layers):
    """Compile one small dyadic circuit and check its exact factorization."""
    from mpmath import mp

    if axis < 2 or axis > 16 or not 4 <= bits <= 256 or not 2 * axis - 1 <= layers <= 64:
        raise ValueError("unsupported block dimensions")
    cm = mp.clone()
    cm.prec = 2 * bits + 128
    width = 1 << (axis - 1).bit_length()
    scalar, ops = _givens(cm, axis, width)
    acc = list(_identity(width))
    for layer in ops + [[] for _ in range(layers - len(ops))]:
        seen = set()

        def apply(i, j, a, b, c, d):
            if i & 1 or not j & 1 or i in seen or j in seen:
                raise ArithmeticError("invalid matching")
            seen.update((i, j))
            q = _pair(cm, a, b, c, d, bits)
            x, y = acc[i], acc[j]
            acc[i] = tuple(_add(_mul(q[0], u), _mul(q[1], v)) for u, v in zip(x, y))
            acc[j] = tuple(_add(_mul(q[2], u), _mul(q[3], v)) for u, v in zip(x, y))

        for i, j, a, b, c, d in layer:
            if i & 1:
                apply(j, i, d, c, b, a)
            else:
                apply(i, j, a, b, c, d)
        red = [i for i in range(0, width, 2) if i not in seen]
        blue = [i for i in range(1, width, 2) if i not in seen]
        for i, j in zip(red, blue, strict=True):
            apply(i, j, 1, 0, 0, 1)
    scale = 4 * bits * layers
    num = tuple(acc)
    # Each component of a matrix-vector product is bounded by this real
    # absolute row sum. The product over a segment is at most 2**(2*h).
    if any(sum(abs(u) + abs(v) for u, v in row) > 2 * width * (1 << scale) for row in num):
        raise Retry("insufficient prediction margin")
    p, q = _factors(num, scale)
    lifted = _rows([_shift(z, 2 * scale) for z in r] if i & 1 else r for i, r in enumerate(q))
    if _multiply(p, lifted) != num:
        raise ArithmeticError("wrong diagonal factorization")
    places = bits + 32
    z = scalar * (1 << places)
    fixed = int(cm.nint(z.real)), int(cm.nint(z.imag))
    return Block(axis, width, scale, fixed, places, num, p, q)


def _act(row, stride, matrix, bits=None):
    """One tensor factor, least significant address first."""
    size = len(matrix)
    span = stride * size
    out = [ZERO] * len(row)
    mask = None if bits is None else (1 << bits) - 1
    for at in range(0, len(row), span):
        for k in range(at, at + stride):
            v = row[k : k + span : stride]
            for j, m in enumerate(matrix):
                q = _dot(m, v)
                out[k + j * stride] = q if mask is None else _mask(q, mask)
    return out


def _apply(row, blocks, which, bits=None, stride=1):
    for b in blocks:
        row = _act(row, stride, getattr(b, which), bits)
        stride *= b.width
    return row


def _residue(x, blocks, h, profile, start):
    """All dyadic buckets. Evaluate full small tensors before masking."""
    scale = sum(b.scale for b in blocks)
    width = scale - h
    if width <= 0:
        return [ZERO] * len(x)
    denominator_mask = (1 << width) - 1
    shifts = [0]
    for b in blocks:
        shifts = [s + (2 * b.scale if i & 1 else 0) for i in range(b.width) for s in shifts]
    shifts *= len(x) // len(shifts)
    # Generate the nonempty width buckets without enumerating input pairs.
    bucket = {}
    for j, s in enumerate(shifts):
        if s < width:
            w = start
            while w < width - s:
                w *= 2
            bucket.setdefault(min(w, width), []).append((j, s))
    ans = [ZERO] * len(x)
    for bits, indices in sorted(bucket.items()):
        profile.buckets += 1
        profile.columns += len(indices)
        profile.largest_bits = max(profile.largest_bits, bits)
        right = _apply(x, blocks, "q", bits)
        mid = [ZERO] * len(x)
        fixed = width - bits
        mask = (1 << bits) - 1
        for j, s in indices:
            mid[j] = _mask(_shift(right[j], s - fixed), mask)
        part = _apply(mid, blocks, "p", bits)
        ans = [_mask(_add(y, _shift(z, fixed)), denominator_mask) for y, z in zip(ans, part)]
    return ans


def nearest(v, r, scale, step):
    """Pick the nearest component in r + 2**-step Z at the requested scale."""
    delta = _sub(v, r)
    m = scale - step
    return _add(r, _shift(_round(delta, m), m))


def _rescale(a, source, target):
    return [_round(z, source - target) for z in a]


def _truncate(a, source, target):
    if target >= source:
        return [_shift(z, target - source) for z in a]
    return [(x >> (source - target), y >> (source - target)) for x, y in a]


@dataclass
class Profile:
    entries: int = 0
    stages: int = 0
    buckets: int = 0
    columns: int = 0
    largest_bits: int = 0
    corrections: int = 0
    wrap_corrections: int = 0
    peak_delta_bits: int = 0


def _check_lift(z, res, exact, scale, step, frac):
    mask = (1 << max(0, scale - step)) - 1
    if res != [_mask(v, mask) if scale > step else ZERO for v in exact]:
        raise ArithmeticError("residue differs from direct tensor")
    if z != _truncate(exact, scale, frac):
        raise ArithmeticError("nearest lift missed the true copy")


def _stages(x, blocks, *, h, group, final, initial, audit, profile):
    """Maintain the induction on componentwise errors at all checkpoints."""
    work = x
    if audit:
        direct = x
    stride = 1
    scale = previous = 0
    profile.entries = len(x)
    if not h >= 4 or not group >= 1 or not final >= 4 * h or not initial >= 1:
        raise ValueError("invalid checkpoint settings")
    for j in range(0, len(blocks), group):
        segment = blocks[j : j + group]
        if prod(b.width for b in segment) > 1 << h:
            raise ValueError("checkpoint interval has too many address bits")
        end = min(len(blocks), j + group)
        profile.stages += 1
        extra = sum(b.scale for b in segment)
        scale += extra
        frac = final if end == len(blocks) else 4 * h
        # The predictor is accurate to an absolute scale, even on large values.
        predict = _apply(work, segment, "c", stride=stride)
        v = _rescale(predict, previous + extra, frac)
        residue = _residue(x, blocks[:end], h, profile, initial)
        digits = _truncate(residue, scale, frac)
        work = [nearest(a, d, frac, h) for a, d in zip(v, digits)]
        for a, b, d in zip(v, work, digits):
            for l, t, r in zip(a, b, d):
                profile.corrections += int(t != l)
                profile.wrap_corrections += int(t != r)
                profile.peak_delta_bits = max(profile.peak_delta_bits, abs(t - l).bit_length())
                if abs(t - l) >= (1 << (frac - h - 1)):
                    raise ArithmeticError("no strict lift margin")
        if audit:
            direct = _apply(direct, segment, "c", stride=stride)
            _check_lift(work, residue, direct, scale, h, frac)
        stride *= prod(b.width for b in segment)
        previous = frac
    return work


def _scale(data):
    """A common (minimal) nonnegative denominator exponent for binary64 inputs."""
    real = [float(t).as_integer_ratio() for t in data.real]
    imag = [float(t).as_integer_ratio() for t in data.imag]
    places = max(b for _, b in real + imag).bit_length() - 1

    def lift(pair):
        a, b = pair
        return a << (places + 1 - b.bit_length())

    return [(lift(x), lift(y)) for x, y in zip(real, imag, strict=True)], places


def layout(axes):
    mod = prod(axes)
    strides = []
    step = 1
    for a in axes:
        strides.append(step)
        step *= 1 << (a - 1).bit_length()

    def index_of(j, weights):
        return sum(u * (j * b % a) for a, u, b in zip(axes, strides, weights, strict=True))

    time = tuple(index_of(j, [1] * len(axes)) for j in range(mod))
    factors = [pow(mod // a, -1, a) for a in axes]
    freq = tuple(index_of(j, factors) for j in range(mod))
    return time, freq, step


def transform(data, axes, *, bits=52, h=9, group=1, final=None, initial=64, audit=False):
    """Positive unitary DFT reference. Shorter vectors are zero padded."""
    a = _row(data)
    axes = tuple(map(index, axes))
    bits, h, group, initial = map(index, (bits, h, group, initial))
    if not axes or any(not 2 <= v <= 16 for v in axes) or prod(axes) > 8192:
        raise ValueError("small reference axes required")
    if any(gcd(x, y) != 1 for i, x in enumerate(axes) for y in axes[:i]):
        raise ValueError("CRT axes must be pairwise coprime")
    if len(a) > prod(axes):
        raise ValueError("grid too short")
    if not 4 <= bits <= 256 or not 4 <= h <= 256 or not 1 <= group <= len(axes):
        raise ValueError("invalid precision or group size")
    final = max(4 * h, bits + 24) if final is None else index(final)
    if not 4 * h <= final <= 4096 or not 1 <= initial <= 1 << 20:
        raise ValueError("invalid final or bucket depth")
    time, freq, padded = layout(axes)
    blocks = tuple(block(v, bits, 2 * max(axes) - 1) for v in axes)
    z, den = _scale(a)
    x = [ZERO] * padded
    for i, t in zip(time, z):
        x[i] = t
    profile = Profile()
    y = _stages(
        x, blocks, h=h, group=group, final=final, initial=initial, audit=audit, profile=profile
    )
    scalar = ONE
    places = 0
    for b in blocks:
        scalar = _mul(scalar, b.scalar)
        places += b.scalar_scale
    if abs(scalar[0]) + abs(scalar[1]) > 2 << places:
        raise Retry("excessive scalar gain")
    out = [_round(_mul(y[i], scalar), places) for i in freq]
    real, imag = np.asarray(out, dtype=object).T
    return Angular(real.copy(), imag.copy(), final + den, profile.stages, None), profile


def inverse_check(data, y, precision=224):
    """Reconstruct the entire inverse and bound both absolute grid errors."""
    from .charts import lift

    x = _row(data)
    with precision_lock, ctx.workprec(precision):
        samples = [lift((a, b), y.fraction_bits) for a, b in y.symbols()]
        factor = arb(len(samples)).sqrt()
        inv = [z / factor for z in acb.dft(samples)]
        if len(inv) < len(x):
            raise ValueError("short proof grid")
        errors = [
            abs(z - (acb(complex(x[i])) if i < len(x) else acb(0))) for i, z in enumerate(inv)
        ]
        total = sum((t * t for t in errors), arb(0)).sqrt()
        peak = arb(0)
        for e in errors:
            peak = peak.max(e)
        return total.upper(), peak.upper()


@lru_cache(maxsize=32)
def _operator(axis, bits, layers, precision):
    """Absolute row and column sums of U* V - I on valid positions."""
    from .charts import lift

    b = block(axis, bits, layers)
    with precision_lock, ctx.workprec(precision):
        normalizer = lift(b.scalar, b.scalar_scale) / arb(axis).sqrt()
        rows = [arb(0) for _ in range(axis)]
        col = arb(0)
        for j in range(axis):
            x = [lift(r[j], b.scale) for r in b.c[:axis]]
            v = acb.dft(x)
            errors = [abs(t * normalizer - int(i == j)) for i, t in enumerate(v)]
            col = col.max(sum(errors, arb(0)))
            rows = [a + e for a, e in zip(rows, errors)]
        upper = arb(0)
        for r in rows:
            upper = upper.max(r)
        return upper.upper(), col.upper()


def bounds(data, axes, bits, profile_grid, precision=224):
    """Uniform coefficient bounds from small matrices and the last mesh.

    Requires the matching grid that transform returned for data, axes, bits.
    There is no transform through the input row in this calculation.
    """
    x = _row(data)
    if len(profile_grid.real) != prod(axes):
        raise ValueError("inconsistent grid length")
    with precision_lock, ctx.workprec(precision):
        residue = arb(0)
        energy = arb(0)
        for a in axes:
            r, c = _operator(a, bits, 2 * max(axes) - 1, precision)
            residual = (r * c).sqrt()
            residue += r * (1 + residue)
            energy += residual * (1 + energy)
        maximum = arb(0)
        norm = arb(0)
        for z in x:
            m = abs(acb(complex(z)))
            maximum = maximum.max(m)
            norm += m * m
        # 1 final dyadic step in each component, scalar row sum <= 2,
        # then round the product. A complex allowance of four mesh units suffices.
        slack = 4 * arb(len(profile_grid.real)).sqrt() * two(-profile_grid.fraction_bits)
        return (energy * norm.sqrt() + slack).upper(), (residue * maximum + slack).upper()


@dataclass(frozen=True)
class Report:
    stages: Profile | CarryProfile | None
    disks: object
    grid_norm: float
    grid_max: float
    axes: tuple[int, ...]
    bits: int
    h: int | None
    shifted: bool


def _budget(row, eps_bits, nerr, eerr, shifted, precision):
    """Compose grid, endpoints, optional constant perturbation and point disks."""
    from . import windowed

    n = len(row) - 1
    p = [acb(complex(z)) for z in row]
    norm = sum((abs(x) ** 2 for x in p), arb(0)).sqrt()
    floor = abs(p[0]).min(abs(p[-1])).lower()
    if not floor > 0:
        raise Retry("uncertain endpoint")
    sh = acb(0)
    if shifted:
        t = two(windowed._ceil(floor) - eps_bits - 8)
        sh = acb(t, t / 2)
    total = (nerr + abs(sh)).upper()
    peak = (eerr + abs(sh)).upper()
    if not (total <= two(-eps_bits - 2) * norm and peak <= two(-eps_bits - 2) * floor):
        raise Retry("checkpoint operator error")
    height = (norm + total).upper()
    inv = (1 + height / (floor - peak)).upper()
    rb = eps_bits + windowed.reserve(n) + max(1, windowed._ceil(inv)) + 8
    delta = (2 * n * arb(n + 1).sqrt() * inv * two(-rb)).upper()
    if not delta < 1:
        raise Retry("point precision")
    cn = ((1 + delta) * (total / norm) + delta).upper()
    ce = ((1 + delta) * (peak / floor) + delta).upper()
    if not (cn <= two(-eps_bits) and ce <= two(-eps_bits)):
        raise Retry("coefficient budget")
    return windowed.Budget(precision, eps_bits, rb, rb + 6, height, total, floor, sh, cn, ce)


def solve(a, axes, *, tolerance=1e-10, bits=58, h=9, group=1, audit=False):
    """Small single-grid deterministic experiment. Declines on an incomplete cover."""
    from select_roots import _inputs

    original, tol = _inputs(a, tolerance)
    start = int(np.flatnonzero(original)[0])
    row = original[start:]
    n = len(row) - 1
    axes = tuple(map(index, axes))
    bits, h, group = map(index, (bits, h, group))
    if not 3 <= n < prod(axes) <= 512:
        raise ValueError("finite root experiment requires 3 <= active degree < grid <= 512")
    y, info = transform(row, axes, bits=bits, h=h, group=group, audit=audit)
    return _readout(row, start, tol, axes, bits, y, info, h, audit, "roots-checkpoints")


def _readout(row, start, tol, axes, bits, y, info, h, audit, detail, *, grid_bounds=bounds):
    """Finite common disk solver with the encoder's own absolute error estimates."""
    from math import frexp
    from five_stage import FiveStageResult
    from . import packets, windowed
    from .charts import lift

    n = len(row) - 1
    target = 1 - frexp(tol)[1]
    precision = max(224, 2 * bits + 96, target + 128)
    with precision_lock, ctx.workprec(precision):
        diff, peak = grid_bounds(row, axes, bits, y, precision)
        if audit:
            dn, de = inverse_check(row, y, precision)
            if not (dn <= diff and de <= peak):
                raise ArithmeticError("inverse outside predicted operator bound")
        samples = tuple((int(x), int(z)) for x, z in y.symbols())
        window = packets.Window(1, n - 1, 1, 1)
        band = packets.Band(
            window, axes, samples, y.fraction_bits, max(x * x + z * z for x, z in samples)
        )
        s = packets.Surrogate(n, (complex(row[0]),), (complex(row[-1]),), (band,), precision)
        stats = windowed.Profile()
        for shifted in (False, True):
            stats.attempts += 1
            work = _budget(row, target, diff, peak, shifted, precision)
            try:
                pts = windowed._cover(
                    s,
                    work,
                    stats,
                    34 if shifted else 26,
                    (target + 16) * int(shifted),
                    align_to=len(samples),
                )
            except Retry:
                if shifted:
                    raise
                continue
            z = [acb(0)] * start + [lift(p, work.root_bits + 4) for p in pts]
            if not all(w.is_exact() and w.is_finite() for w in z):
                raise Retry("non-dyadic point")
            bound = windowed._float_bound
            cn, ce = bound(work.norm_bound), bound(work.envelope_bound)
            if not (cn <= tol and ce <= tol):
                raise Retry("report rounded outside tolerance")
            report = Report(
                info,
                windowed.Certificate(work, stats, len(samples), y.fraction_bits),
                bound(diff),
                bound(peak),
                axes,
                bits,
                h,
                shifted,
            )
            return FiveStageResult(z, cn, ce, "local", detail, report)
    raise Retry("no complete cover")
