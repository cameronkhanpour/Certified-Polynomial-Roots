"""Finite-size reference for the short-precision Fourier reduction.

The transform uses exact integer instructions with dyadic coefficients
and a common absolute grid. Small odd CRT axes use direct dyadic matrices.
Power-of-two axes use a conventional normalized butterfly schedule. This
tests the data representation, not the asymptotically fast Walsh circuit.
No alternate rounding or cap can turn this experiment into a verified
answer by itself. The main solver is independent of this experiment.
"""
from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
import math
import operator
import random

from flint import acb, arb, ctx
import numpy as np

from .charts import fixed, lift
from .local import precision_lock, two

Pair = tuple[int, int]
ZERO = (0, 0)


def grid(value: int, step: int, offset: int) -> int:
    """Unbiased for offset uniform on range(step), including negative values."""
    if not 0 <= offset < step:
        raise ValueError("expected a positive step and an offset in range")
    return step * ((value + offset) // step)


@dataclass
class Rounding:
    """Generate or replay a short-prefix stochastic rounding experiment.

    The generator is seeded for reproducibility. All fields are counters
    except mode, prefix (random prefix length), cap and the PRNG. We draw
    the full offset even when a prefix suffices, so that runs with different
    prefix widths can be coupled. No full transform is needed in a packet
    implementation to find a component in a high-precision query.
    """

    mode: str = "stochastic"
    seed: int = 1
    prefix: int = 16
    cap: int | None = None

    def __post_init__(self):
        if self.mode not in ("stochastic", "floor", "nearest"):
            raise ValueError("expected stochastic, floor or nearest rounding")
        if self.prefix < 0 or (self.cap is not None and self.cap < 0):
            raise ValueError("prefix and cap must be nonnegative")
        self.stream = random.Random(self.seed)
        self.decisions = self.ambiguous = self.refined = self.dropped = 0

    def begin(self, n):
        """Ordinary independent offsets need no per-array initialization."""

    def take(self, value: int, shift: int, *, error=0):
        """Round value / 2**shift to integers, optionally given a coarse error interval."""
        self.decisions += 1
        if shift <= 0:
            return value << -shift
        if self.mode == "nearest":
            return (value + (1 << (shift - 1))) >> shift
        if self.mode == "floor":
            return value >> shift
        offset = self.stream.getrandbits(shift)
        lowbits = max(0, shift - self.prefix)
        low = offset >> lowbits << lowbits
        high = low + (1 << lowbits) - 1
        a = (value - error + low) >> shift
        b = (value + error + high) >> shift
        if a == b:
            return a
        self.ambiguous += 1
        if self.cap is None or self.refined < self.cap:
            self.refined += 1
            return (value + offset) >> shift
        self.dropped += 1
        return a

    def decide(self, lo: int, hi: int, shift: int, query):
        """Round an unknown integer. Call query only for an ambiguous interval."""
        if lo > hi or shift <= 0 or hi - lo > 1 << shift:
            raise ValueError("invalid dyadic enclosure")
        if self.mode != "stochastic":
            raise ValueError("lazy final decisions use stochastic rounding")
        self.decisions += 1
        v = self.stream.getrandbits(shift)
        a = (lo + v) >> shift
        if a == (hi + v) >> shift:
            return a
        self.ambiguous += 1
        if self.cap is not None and self.refined >= self.cap:
            self.dropped += 1
            return a
        value = query()
        if not lo <= value <= hi:
            raise ArithmeticError("fine result escaped its coarse enclosure")
        self.refined += 1
        return (value + v) >> shift


def _times(u: Pair, v: Pair) -> Pair:
    a, b = u
    c, d = v
    return a * c - b * d, a * d + b * c


def _scalar_units(x, bits, rounding):
    num, den = float(x).as_integer_ratio()
    return rounding.take(num, den.bit_length() - 1 - bits)


def snap(x, bits, rounding):
    """Exact binary64 input conversion including subnormals."""
    z = complex(x)
    return (_scalar_units(z.real, bits, rounding), _scalar_units(z.imag, bits, rounding))


@lru_cache(maxsize=64)
def _phases(m, divisor, bits):
    with precision_lock, ctx.workprec(bits + 56):
        norm = 1 / arb(divisor).sqrt()
        table = []
        for k in range(m):
            sin, cos = (arb(2 * k) / m).sin_cos_pi()
            table.append(fixed(acb(cos, sin) * norm, bits))
        return tuple(table)


def _binary(row, bits, rnd):
    n = len(row)
    out = [ZERO] * n
    j = 0
    for i in range(n):
        out[j] = row[i]
        t = n // 2
        while t and j & t:
            j ^= t
            t >>= 1
        j |= t
    length = 2
    while length <= n:
        rnd.begin(n)
        # Coefficients include the 1/sqrt(2) normalization. The integer
        # arithmetic retains all low digits until the final two roundings.
        coeff = _phases(length, 2, bits)
        base = coeff[0][0]
        half = length // 2
        for i in range(0, n, length):
            for k in range(half):
                a, b = out[i + k]
                x, y = _times(out[i + k + half], coeff[k])
                a *= base
                b *= base
                out[i + k] = (rnd.take(a + x, bits), rnd.take(b + y, bits))
                out[i + k + half] = (rnd.take(a - x, bits), rnd.take(b - y, bits))
        length *= 2
    return out


def _axis(row, bits, rnd):
    n = len(row)
    if n & (n - 1) == 0:
        return _binary(row, bits, rnd)
    rnd.begin(n)
    table = _phases(n, n, bits)
    out = []
    for k in range(n):
        a = b = 0
        for i, z in enumerate(row):
            c, d = _times(z, table[i * k % n])
            a += c
            b += d
        out.append((rnd.take(a, bits), rnd.take(b, bits)))
    return out


def _lengths(axes):
    axes = tuple(map(operator.index, axes))
    if not axes or any(m < 2 or (m & (m - 1) and m > 257) for m in axes):
        raise ValueError("use powers of two and small axes between 2 and 257")
    if any(math.gcd(a, b) > 1 for i, a in enumerate(axes) for b in axes[i + 1 :]):
        raise ValueError("the axes must be pairwise coprime")
    return axes


@lru_cache(maxsize=32)
def layout(axes):
    """Permute the time and frequency labels separately, using a mixed-radix layout."""
    axes = _lengths(axes)
    n = math.prod(axes)
    weight = [pow(n // m, -1, m) for m in axes]
    steps = [math.prod(axes[:i]) for i in range(len(axes))]
    inp = tuple(sum((j % m) * d for d, m in zip(steps, axes)) for j in range(n))
    out = tuple(sum((j * b % m) * d for b, d, m in zip(weight, steps, axes)) for j in range(n))
    return inp, out


def transform(values, axes, rnd, *, phase_bits=128):
    """Positive-sign normalized transform of integer complex pairs.

    Return pairs in the same units as the input. Every intermediate
    butterfly result gets snapped to this same grid.
    """
    axes = _lengths(axes)
    phase_bits = operator.index(phase_bits)
    if phase_bits < 8 or len(values) != math.prod(axes):
        raise ValueError("incompatible transform size or phase precision")
    inp, out = layout(axes)
    work = [ZERO] * len(values)
    for j, z in zip(inp, values):
        work[j] = (operator.index(z[0]), operator.index(z[1]))
    stride = 1
    for m in axes:
        for block in range(0, len(work), m * stride):
            for j in range(block, block + stride):
                part = slice(j, j + m * stride, stride)
                work[part] = _axis(work[part], phase_bits, rnd)
        stride *= m
    return [work[j] for j in out]


def intervals(n, edge):
    """Disjoint coefficient cores. Both endpoint strips remain exact."""
    if not 1 <= edge or n + 1 < 4 * edge:
        raise ValueError("invalid endpoint strip width")
    w = edge
    while n + 1 - 2 * w > 4 * w:
        yield w, w
        yield n + 1 - 2 * w, w
        w *= 2
    gap = n + 1 - 2 * w
    # The asymptotic construction has w>=4. Also allow small tests.
    for r in range(4):
        lo, hi = r * gap // 4, (r + 1) * gap // 4
        if hi > lo:
            yield w + lo, hi - lo


def _ones(row, b):
    """Exact convolution with b unit entries."""
    out = []
    t = 0
    for i in range(len(row) + b - 1):
        if i < len(row):
            t += row[i]
        if i >= b:
            t -= row[i - b]
        out.append(t)
    return out


@dataclass(frozen=True)
class Window:
    """A plateau with one or two lengths of moving-average filters."""

    start: int
    length: int
    b: int
    q: int
    a: int = 1
    extra: int = 0

    def __post_init__(self):
        if self.length < 1 or self.q < 1 or self.b < 1 or self.b & (self.b - 1):
            raise ValueError("invalid window parameters")
        if self.a < 1 or self.a & (self.a - 1) or self.extra < 0:
            raise ValueError("invalid second window width or count")
        if self.start < self.h:
            raise ValueError("window reaches below coefficient zero")

    @property
    def h(self):
        return (self.b - 1) * self.q + (self.a - 1) * self.extra

    @property
    def left(self):
        return self.start - self.h

    @property
    def right(self):
        return self.start + self.length + self.h - 1

    def reflected(self, n):
        return Window(
            n + 1 - self.start - self.length, self.length, self.b, self.q, self.a, self.extra
        )

    def coefficients(self):
        """Exact dyadic coefficients as a tuple of numerators and a grid exponent."""
        nums = [1] * (self.length + self.h)
        for _ in range(self.q):
            nums = _ones(nums, self.b)
        for _ in range(self.extra):
            nums = _ones(nums, self.a)
        return nums, self.q * (self.b.bit_length() - 1) + self.extra * (self.a.bit_length() - 1)

    def kernel(self, z):
        first = (
            z**self.left
            * _geometric(z, self.length + self.h)
            * (_geometric(z, self.b) / self.b) ** self.q
        )
        if not self.extra:
            return first
        return first * (_geometric(z, self.a) / self.a) ** self.extra


def _geometric(z, k):
    """1 + z + ... + z**(k-1), including z=1 without division."""
    a = acb(0)
    y = acb(1)
    for j in reversed(range(k.bit_length())):
        a = a * (1 + y)
        y = y * y
        if (k >> j) & 1:
            a += y
            y *= z
    return a


def _phase(j, m):
    sin, cos = (arb(2 * (j % m)) / m).sin_cos_pi()
    return acb(cos, sin)


@dataclass(frozen=True)
class Band:
    """A transform, plus just enough information for a local query."""

    window: Window
    axes: tuple[int, ...]
    samples: tuple[Pair, ...]
    exponent: int
    height_squared: int
    unpacked: bool = False
    common: tuple[Pair, ...] | None = None
    offset: int = 0

    @property
    def mesh_exponent(self):
        """Exponent used by the arithmetic, before any exact half-sums."""
        return self.exponent - int(self.unpacked)

    def full_grid(self, cache):
        """Unscaled ball DFT. The cache belongs to one reconstruction at one precision."""
        base = self.samples if self.common is None else self.common
        key = ("dft", id(base))
        if key not in cache:
            cache[key] = acb.dft([acb(x, y) for x, y in base])
        return cache[key]

    def coefficients(self, cache=None):
        """Full inverse for independent checks, bypassing the local query."""
        m = len(self.samples)
        row = self.full_grid({} if cache is None else cache)
        weights, exp = self.window.coefficients()
        factor = 1 / arb(m).sqrt()
        return [
            row[(self.window.left + j + self.offset) % m] * (arb((w, -exp - self.exponent)) * factor)
            for j, w in enumerate(weights)
        ]

    def evaluate(self, z, degree, *, reverse=False, cut=None):
        """Return a truncated value, rigorous absolute tail bound and count.

        The nearest sample index is only a performance hint. The chord
        estimate uses the actual distance of z from the selected center.
        """
        z = acb(z)
        m = len(self.samples)
        window = self.window.reflected(degree) if reverse else self.window
        cut = m // 2 if cut is None else min(operator.index(cut), m // 2)
        if cut < 0:
            raise ValueError("expected a nonnegative cut")
        center = round(m * math.atan2(float(z.imag), float(z.real)) / math.tau) % m
        count = min(m, 2 * cut + 1)
        inv = 1 / arb(m).sqrt()
        total = acb(0)
        for j in range(center - cut, center - cut + count):
            k = (-j if reverse else j) % m
            u = lift(self.samples[k], self.exponent)
            if reverse:
                u *= _phase(degree * j, m)
            total += u * window.kernel(z * _phase(-j, m))
        if count == m:
            return total * inv, arb(0), count

        # The two tails have at most two samples per circular distance.
        # Bound them on doubling intervals so that no omitted samples are read.
        offset = abs(z - _phase(center, m))
        R = abs(z).max(arb(1))
        factor = R**window.right * arb((self.height_squared, -2 * self.exponent)).sqrt() * inv
        lo = cut + 1
        bound = arb(0)
        while lo <= m // 2:
            hi = min(2 * lo, m // 2 + 1)
            gap = arb(4 * lo) / m - offset
            if gap > 0:
                scale = (1 + R) / gap
                small = arb(1).min(scale / window.b)
                big = arb(window.length + window.h).min(scale)
            else:
                small = arb(1)
                big = arb(window.length + window.h)
            short = small**window.q
            if window.extra and gap > 0:
                short *= arb(1).min(scale / window.a) ** window.extra
            bound += 2 * (hi - lo) * big * short
            lo = hi
        return total * inv, (bound * factor).upper(), count


@dataclass(frozen=True)
class Surrogate:
    """One physical polynomial given by two endpoint strips and window samples.

    The expensive inverse conversion is for cross-checking or driving a
    separate verified solver in experiments. It is absent from the bound.
    """

    n: int
    low: tuple[complex, ...]
    high: tuple[complex, ...]
    bands: tuple[Band, ...]
    precision: int

    def coefficients(self):
        with precision_lock, ctx.workprec(self.precision):
            out = [acb(0) for _ in range(self.n + 1)]
            cache = {}
            for band in self.bands:
                for k, z in enumerate(band.coefficients(cache), band.window.left):
                    out[k] += z
            for k, (lo, hi) in enumerate(zip(self.low, reversed(self.high))):
                out[k] += acb(lo)
                out[self.n - k] += acb(hi)
            return out

    def evaluate(self, z, *, reverse=False, cut=None):
        with precision_lock, ctx.workprec(self.precision):
            lo, hi = self.low, self.high
            if reverse:
                lo, hi = hi[::-1], lo[::-1]
            z = acb(z)

            def strip(row):
                # Balanced evaluation avoids interval width growth exponential
                # in the length of a complex Horner chain.
                t = z
                a = list(map(acb, row))
                while len(a) > 1:
                    if len(a) % 2:
                        a.append(acb(0))
                    a = [a[i] + t * a[i + 1] for i in range(0, len(a), 2)]
                    t = t * t
                return a[0]

            value = strip(lo) + z ** (self.n + 1 - len(hi)) * strip(hi)
            bound = arb(0)
            read = 0
            for band in self.bands:
                y, r, c = band.evaluate(z, self.n, reverse=reverse, cut=cut)
                value += y
                bound += r
                read += c
            return value, bound.upper(), read


def windows(n, edge, q, extra, odd, compact):
    """Yield the same plateau and axis descriptions for both finite readouts."""
    product = math.prod(odd)
    if compact:
        mid = (n + 1) // 2
        pieces = [(edge, mid - edge), (mid, n + 1 - mid - edge)]
        # The support is strictly shorter than 2*length. For the smallest
        # strips cap the available space separately to protect both endpoints.
        ratio, padding = (4 if extra else 2), 2
    else:
        pieces = intervals(n, edge)
        ratio, padding = (16 if extra else 8), 8
    for start, length in pieces:
        b = 1 << max(0, (length // (ratio * q)).bit_length() - 1)
        a = 1 << max(0, (length // (ratio * extra)).bit_length() - 1) if extra else 1
        while (b - 1) * q + (a - 1) * extra >= min(start, n + 1 - start - length):
            if (b - 1) * q >= (a - 1) * extra:
                b //= 2
            else:
                a //= 2
        window = Window(start, length, b, q, a, extra)
        pa = 1 << max(1, ((padding * length - 1) // product).bit_length())
        axes = odd + (pa,)
        yield window, axes


def window_groups(n, edge, q, extra, odd, compact, *, share=False, real=False):
    """Return (one or two logical bands, axes) per actual forward call.

    In the shared schedule the center is contiguous, so a single plateau
    suffices. For real data carry two rows as the components of one row.
    Each component uses its own physical residues, including wraparound.
    """
    if not share:
        for w, axes in windows(n, edge, q, extra, odd, compact):
            yield (w,), axes
        return
    if edge < 1 or 4 * edge > n + 1 or q < 1 or extra < 0:
        raise ValueError("invalid window partition")
    odd_part = math.prod(odd)

    def group(*pieces):
        bands = []
        for start, length in pieces:
            # Keep both box lengths proportional to the core asymptotically.
            b = 1 << max(0, (length // (64 * q)).bit_length() - 1)
            a = 1 << max(0, (length // (64 * extra)).bit_length() - 1) if extra else 1
            w = Window(start, length, b, q, a, extra)
            if w.left <= 0 or w.right >= n:
                raise ValueError("shared window crosses endpoint")
            bands.append(w)
        need = max(w.length + 2 * w.h for w in bands)
        binary = 1 << max(6 if odd else 1, ((need - 1) // odd_part).bit_length())
        return tuple(bands), odd + (binary,)

    pos = edge
    while n + 1 - 2 * pos > 4 * pos:
        left, right = (pos, pos), (n + 1 - 2 * pos, pos)
        if real:
            yield group(left, right)
        else:
            yield group(left)
            yield group(right)
        pos *= 2
    gap = n + 1 - 2 * pos
    if real:
        yield group((pos, gap // 2), (pos + gap // 2, gap - gap // 2))
    else:
        yield group((pos, gap))


def _unpack_pair(samples):
    """Return twice each spectrum, so the half-step is exact on a dyadic mesh."""
    x, y = [], []
    for j, (a, b) in enumerate(samples):
        c, d = samples[-j]
        x.append((a + c, b - d))
        y.append((b + d, c - a))
    return tuple(x), tuple(y)


def encode(
    coefficients,
    *,
    bits=48,
    edge=None,
    q=None,
    extra=0,
    odd=(3, 5),
    rnd=None,
    precision=192,
    compact=False,
    transform_engine=None,
    share_windows=False,
    grid_for_length=None,
    joint_counts=None,
):
    """Build the reference surrogate of a binary64 coefficient row.

    Inputs are ascending, and the two endpoints must be nonzero. Normalization
    uses exact integer squares. Small sizes can select a shorter taper, or
    untapered b=1 when the asymptotic width would be below one.
    Set extra to a positive integer for two separate taper lengths.
    Compact packing uses two middle windows and smaller sample grids.
    share_windows=True joins neighboring center intervals, and packs two
    real windows into one transform on a real coefficient row.
    A transform engine may replace the scalar butterflies for experiments.
    Such a caller must supply its own rounding and phase error analysis.
    """
    from .blocks import _units

    row = np.asarray(coefficients, dtype=np.complex128)
    if row.ndim != 1 or len(row) < 4 or not np.all(np.isfinite(row)) or not row[0] or not row[-1]:
        raise ValueError("expected at least four finite coefficients with nonzero endpoints")
    n = len(row) - 1
    if compact:
        if edge is not None:
            raise ValueError("compact packing chooses the endpoint strip length")
        edge = (n + 1) // 4
    bits = operator.index(bits)
    edge = max(1, (n + 1) // 8) if edge is None else operator.index(edge)
    q = n.bit_length() if q is None else operator.index(q)
    extra = operator.index(extra)
    if extra < 0:
        raise ValueError("invalid secondary taper count")
    precision = operator.index(precision)
    odd = tuple(map(operator.index, odd))
    if any(m % 2 == 0 for m in odd) or bits < 1 or q < 1 or precision < bits + 32 or precision < 96:
        raise ValueError("invalid odd factors, precision or taper degree")
    _lengths(odd + (2,))
    rnd = Rounding() if rnd is None else rnd
    energy = sum(a * a + b * b for z in row for a, b in [_units(z)])
    logB = ((energy - 1).bit_length() + 1) // 2 - 1074
    logU = ((n - 1).bit_length() + 1) // 2
    exponent = bits + logU - logB
    bands = []
    groups = window_groups(
        n,
        edge,
        q,
        extra,
        odd,
        compact,
        share=share_windows,
        real=share_windows and not row.imag.any(),
    )
    if joint_counts is not None:
        from . import shared_grid
        if share_windows or compact or grid_for_length is None or transform_engine is None:
            raise ValueError("joint spectra use the standard partition and their own grid")
        bands = shared_grid.encode(row, groups, exponent, rnd, transform_engine, joint_counts,
                                   grid_for_length)
        groups = ()
    for group, axes in groups:
        if grid_for_length is not None:
            axes = tuple(map(operator.index, grid_for_length(max(w.length for w in group))))
            if not axes or any(a < 2 or math.gcd(a, math.prod(axes[:j])) != 1
                               for j, a in enumerate(axes)):
                raise ValueError("grid needs coprime axes of size at least two")
            if transform_engine is None:
                _lengths(axes)
            if any(w.length+2*w.h > math.prod(axes) for w in group):
                raise ValueError("grid aliases the taper support")
        data = [ZERO] * math.prod(axes)
        dual = len(group) == 2
        for plane, window in enumerate(group):
            start, length = window.start, window.length
            rnd.begin(length)
            for k in range(start, start + length):
                j = k % len(data)
                if dual:
                    value = _scalar_units(row[k].real, exponent, rnd)
                    data[j] = (data[j][0], value) if plane else (value, 0)
                else:
                    data[j] = snap(row[k], exponent, rnd)
        if transform_engine is None:
            samples = tuple(transform(data, axes, rnd, phase_bits=precision - 32))
        else:
            samples = tuple(transform_engine(data, axes, rnd))
            if len(samples) != len(data):
                raise ArithmeticError("wrong sample count")
        spectra = _unpack_pair(samples) if dual else (samples,)
        for window, values in zip(group, spectra):
            height = max(x * x + y * y for x, y in values)
            bands.append(Band(window, axes, values, exponent + int(dual), height, dual))
    return Surrogate(
        n,
        tuple(map(complex, row[:edge])),
        tuple(map(complex, row[-edge:])),
        tuple(bands),
        precision,
    )
