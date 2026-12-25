"""Dyadic models on rings, with outward coefficient error estimates.

An entire arithmetic progression of coefficients is handled at once.
Moment transposition replaces the loop over the Taylor orders for each
input. Chirp convolution replaces the long row-by-row butterfly networks.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import NamedTuple

from flint import acb, acb_poly, arb
from dyadic_arithmetic import convolve

from .local import Retry, mass, two, product


@dataclass(frozen=True)
class Plan:
    n: int
    bits: int
    tau: int
    length: int
    last: int
    degree: int
    count: int
    w: int
    grid: int
    steps: tuple[int, int]
    protected: int
    radius_bits: int
    accuracy: int
    exterior: int
    merge: int


def plan(n, bits, tau, *, span=None):
    if n < 1 or not 1 <= bits <= 1078 or not 3 <= tau <= 2100:
        raise ValueError("invalid degree or precision")
    t = n.bit_length()
    length = bits + tau + t + 16
    if span is not None and not 1 <= span <= length:
        raise ValueError("span must be between 1 and L")
    last = (
        0
        if n <= 4 * length and span is None
        else 1 << max(1, ((n - 1) // (span or length)).bit_length())
    )
    count = 1 if not last else 8 * (3 * last - 2)
    # A single chart saves two complete families of rings at small degree.
    # Its disk reaches modulus three and needs a larger height budget.
    w = tau + t + 2 * (length if last else max(n, length)) + 12
    d = min(length, n)
    while True:
        grid = (count * (d + 1)).bit_length()
        s = 4 + 2 * d.bit_length()
        r0 = bits + 3 + grid
        j0 = r0 + 5 + s
        r1 = j0 + w + 4 + grid
        j = r1 + s + 10
        a = tau + 3
        sep = j + w + t + 8
        h = max(sep + 2 * a + 20, bits + 2 * t + 3 * a + 12)
        g = j + h + 16
        need = min(n, w + g + 8)
        if need <= d:
            break
        d = need
    return Plan(
        n, bits, tau, length, last, d, count, w, grid, (r0, r1), j, h, g, 1 << s, h - 2 * a - 10
    )


class Chart(NamedTuple):
    f: acb_poly
    omega: acb
    sigma: int
    radial: arb

    def point(self, v):
        if self.sigma:
            return self.omega * (self.radial + v / self.sigma)
        return 2 * v


def _floor(x, bits):
    a, b = x.mid().man_exp()
    shift = int(b) + bits
    return int(a) << shift if shift >= 0 else int(a) >> -shift


def fixed(z, bits):
    return _floor(z.real, bits), _floor(z.imag, bits)


def lift(point, bits):
    x, y = point
    return acb(arb((x, -bits)), arb((y, -bits)))


def _moments(weights, points, d):
    """Expansion of sum_j w_j / (1-u_j t) to order d at the origin."""
    layer = [(acb_poly([w]), acb_poly([1, -u])) for w, u in zip(weights, points)]
    while len(layer) > 1:
        next_rows = []
        for (a, b), (c, e) in zip(layer[::2], layer[1::2]):
            next_rows.append((a * e + b * c, b * e))
        if len(layer) % 2:
            next_rows.append(layer[-1])
        layer = next_rows
    top, _ = layer[0]
    # Positive geometric products control interval growth. For each u,
    # 1/(1-ut) = prod_h (1+u^(2^h) t^(2^h)), modulo t^(d+1).
    step = 1
    while step <= d:
        v = product(acb_poly([1, u]) for u in points)
        terms = [acb(0)] * (d + 1)
        for i in range(1 + min(v.degree(), d // step)):
            terms[step * i] = v[i]
        top = (top * acb_poly(terms)).truncate(d + 1)
        step *= 2
        points = [u * u for u in points]
    return [top[j] for j in range(d + 1)]


def _falling(moments, scale):
    """Transpose the product tree for the basis prod_{j<i} (x-j/scale)."""
    out = []

    def visit(start, row):
        n = len(row)
        if n == 1:
            out.append(row[0])
            return acb_poly([-arb(start) / scale, 1])
        h = n // 2
        left = visit(start, row[:h])
        v = acb_poly(row[::-1]) * left
        right = visit(start + h, [v[n - 1 - i] for i in range(n - h)])
        return left * right

    visit(0, moments)
    return out


def _bucket(weights, residue, m, d, scale, factors):
    if not weights or all(z.is_zero() for z in weights):
        return [acb(0)] * (d + 1)
    # A singleton also represents a length-one progression.
    pts = [arb(residue + m * j) / scale for j in range(len(weights))]
    moments = _moments(weights, pts, d)
    v = _falling(moments, scale)
    return [x * y for x, y in zip(v, factors)]


def _packed(values, bits):
    ints = [fixed(z, bits) for z in values]
    mag = max(z.abs_upper() for z in values)
    error = max((z - lift(a, bits)).abs_upper() for z, a in zip(values, ints))
    return ints, mag, error


class Chirp:
    """Positive-sign DFT. Use the same enclosed phase table for all orders."""

    def __init__(self, m, bits):
        self.bits = bits
        self.m = m
        sine, cosine = (arb(1) / m).sin_cos_pi()
        step = acb(cosine, sine)
        phase = [acb(1)]
        for _ in range(1, 2 * m):
            phase.append(phase[-1] * step)
        self.directions = phase[::2]
        self.twist = [phase[(j * j) % (2 * m)] for j in range(m)]
        self.kernel = _packed([self.twist[abs(j)].conjugate() for j in range(1 - m, m)], bits)

    def apply(self, x):
        if len(x) != self.m:
            raise ValueError("wrong transform length")
        m = self.m
        a, A, e = _packed([z * w for z, w in zip(x, self.twist)], self.bits)
        b, B, f = self.kernel
        values = convolve(a, b)
        rad = (m * (A * f + B * e + e * f)).upper()
        error = acb(arb(0, rad), arb(0, rad))
        return [(lift(values[m - 1 + j], 2 * self.bits) + error) * self.twist[j] for j in range(m)]


def _snap(coeffs, work):
    # Allocate a quarter of the error to the coefficient enclosures.
    bits = work.accuracy + work.degree.bit_length() + 6
    limit = two(-bits + 3)
    result = []
    for z in coeffs:
        if not z.is_finite():
            raise Retry("nonfinite model")
        x = lift(fixed(z, bits), bits)
        if not (z - x).abs_upper() <= limit:
            raise Retry("wide model interval")
        result.append(x)
    row = acb_poly(result)
    if not mass(row) <= two(work.w):
        raise Retry("model exceeded its majorant")
    return row


def _ring(coeffs, work, sigma, edge):
    m = 8 * sigma
    r = 1 - arb(1 if edge else 3) / (2 * sigma)
    stop = work.n if edge else min(work.n, 2 * sigma * (work.accuracy + work.w + 8))
    d = min(stop, work.degree)
    scale = 1 << stop.bit_length()
    factors = [arb(1)]
    for i in range(1, d + 1):
        factors.append(factors[-1] * scale / (r * sigma * i))
    v = arb(1)
    weights = []
    for z in coeffs[: stop + 1]:
        weights.append(z * v)
        v *= r
    buckets = [_bucket(weights[j::m], j, m, d, scale, factors) for j in range(m)]
    fft = Chirp(m, work.accuracy + work.w + work.n.bit_length() + 48)
    rows = [fft.apply(column) for column in zip(*buckets)]
    for coeffs, omega in zip(zip(*rows), fft.directions):
        yield Chart(_snap(coeffs, work), omega, sigma, r)


def charts(row, shifts, work, stats):
    """row is oriented. The unshifted constant coefficient is the divisor."""
    f = [z / row[0] for z in row]
    f[0] = acb(1) + shifts[0]
    f[-1] *= 1 + shifts[1]
    if not work.last:
        v = _snap([z * two(j) for j, z in enumerate(f)], work)
        stats.charts += 1
        yield Chart(v, acb(1), 0, arb(0))
        return
    sigma = 2
    while sigma <= work.last:
        for chart in _ring(f, work, sigma, False):
            stats.charts += 1
            yield chart
        sigma *= 2
    for chart in _ring(f, work, work.last, True):
        stats.charts += 1
        yield chart
