"""Fixed-grid Gaussian arithmetic for deterministic recovery.

Every pair stores two integers with one shared, *external* binary scale.
Only exact integer operations occur here, including in FFT construction.
"""
from __future__ import annotations

from math import isqrt

Point = tuple[int, int]
ZERO = (0, 0)


def mul(x, y):
    # Keep the common small case cheap. At larger sizes use FLINT only
    # as an integer arithmetic library, never for root isolation.
    if min(x.bit_length(), y.bit_length()) <= 2048:
        return x * y
    from flint import fmpz
    return int(fmpz(x) * y)


def div(x, y):
    """Signed floor. Large quotients use the integer library as well."""
    if y.bit_length() <= 128 or x.bit_length() <= 2048:
        return x // y
    from flint import fmpz
    return int(fmpz(x) // y)


def norm(z: Point) -> int:
    return abs(z[0]) + abs(z[1])


def peak(z: Point) -> int:
    return max(abs(z[0]), abs(z[1]))


def weight(poly):
    return sum(map(norm, poly))


def product(a: Point, b: Point) -> Point:
    x, y = a
    u, v = b
    return mul(x, u) - mul(y, v), mul(x, v) + mul(y, u)


def times(a: Point, b: Point, bits: int) -> Point:
    x, y = product(a, b)
    return x >> bits, y >> bits


def quotient(a: Point, b: Point, bits: int) -> Point:
    """Floor the components of 2**bits * a/b."""
    u, v = b
    x, y = product(a, (u, -v))
    den = mul(u, u) + mul(v, v)
    return div(x << bits, den), div(y << bits, den)


def _scaled(v: int, s: int) -> int:
    return v << s if s >= 0 else v >> -s


def rescale(z: Point, s: int) -> Point:
    return _scaled(z[0], s), _scaled(z[1], s)


def _pack(poly, part, width):
    """Signed base-2**(8*width) digits, with no per-digit big shifts."""
    pos = bytearray(len(poly) * width)
    neg = bytearray(len(pos))
    for k, z in enumerate(poly):
        v = z[part]
        if v:
            arr = neg if v < 0 else pos
            arr[k * width:(k + 1) * width] = abs(v).to_bytes(width, "little")
    return int.from_bytes(pos, "little") - int.from_bytes(neg, "little")


def _unpack(x, n, width):
    bias = 1 << (8 * width - 1)
    add = int.from_bytes(bias.to_bytes(width, "little") * n, "little")
    row = (x + add).to_bytes(width * n, "little")
    return [int.from_bytes(row[k:k+width], "little") - bias
            for k in range(0, n * width, width)]


def convolve(a, b):
    """Exact signed Gaussian convolution by three integer products."""
    if not a or not b:
        return []
    n = len(a) + len(b) - 1
    if n <= 10:
        c = [ZERO] * n
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                u, v = product(x, y)
                p, q = c[i+j]
                c[i+j] = (p+u, q+v)
        return c
    ba = max(map(peak, a)).bit_length()
    bb = ba if a is b else max(map(peak, b)).bit_length()
    width = (ba + bb + min(len(a), len(b)).bit_length() + 3 + 7) // 8
    x, y = _pack(a, 0, width), _pack(a, 1, width)
    if a is b:
        real, imag = mul(x+y, x-y), 2*mul(x, y)
    else:
        u, v = _pack(b, 0, width), _pack(b, 1, width)
        xu, yv = mul(x, u), mul(y, v)
        real, imag = xu-yv, mul(x+y, u+v) - xu - yv
    return list(zip(_unpack(real, n, width), _unpack(imag, n, width)))


def _corner_mul(x, y, sx, sy):
    return sx*x - sy*y, sy*x + sx*y


def translate(parent, sx, sy, keep):
    """First keep coefficients of f((sx+i*sy)/8+X/2), floored once.

    For a long polynomial clear the factorials and the dyadic denominator
    before convolution. The signed divisions at the end are exact floors.
    """
    d = len(parent)-1
    if d <= 12:
        # Horner in (corner + 4X) / 8. All entries share the growing
        # denominator, including those unaffected by the translation.
        c = [parent[-1]]
        for i in range(d-1, -1, -1):
            k = 3*(d-i)
            x, y = parent[i]
            u, v = x << k, y << k
            row = []
            for a, b in c:
                r, s = _corner_mul(a, b, sx, sy)
                row.append((u+r, v+s))
                u, v = a << 2, b << 2
            if len(row) < keep:
                row.append((u, v))
            c = row
        return [(a >> (3*d), b >> (3*d)) for a, b in c[:keep]]

    fac = [1]
    for k in range(1, d+1):
        fac.append(mul(fac[-1], k))
    a = [(mul(x, f), mul(y, f)) for (x, y), f in zip(parent, fac)]
    b = []
    x, y = 1, 0
    for j in range(d+1):
        w = div(fac[-1], fac[j]) << (3*(d-j))
        b.append((mul(w, x), mul(w, y)))
        x, y = _corner_mul(x, y, sx, sy)
    raw = convolve(a[::-1], b)
    out = []
    for k in range(keep):
        x, y = raw[d-k]
        den = mul(fac[k], fac[-1]) << (3*d + k)
        out.append((div(x, den), div(y, den)))
    return out


def _graeffe(f, bits, convolution=convolve):
    """One step of root squaring, flooring after the exact difference."""
    ev, od = f[::2], f[1::2]
    x = convolution(ev, ev)
    y = [ZERO] + convolution(od, od)
    x += [ZERO] * (len(f)-len(x))
    y += [ZERO] * (len(f)-len(y))
    return [((u-p) >> bits, (v-q) >> bits) for (u, v), (p, q) in zip(x, y)]


def excludes(f, error, degree, scale=0, *, convolution=convolve):
    """Certify no zero of the exact polynomial in |X| <= 2**scale.

    The coefficients in f approximate the exact local polynomial with
    total component error <= error (including any omitted high terms).
    False is conservative. With the restart's mass and error bounds it
    also implies a zero within sixteen times the tested radius.
    """
    if not f:
        return False
    high = peak(f[0]).bit_length()
    if not high:
        return False
    # Largest constant component in [1,2). The normalization is dyadic.
    log = degree.bit_length()
    bits = (degree+7)//8 + 16*log + 64
    unit = 1 << bits
    s = bits + 1 - high
    e = _scaled(error, s + scale*degree) + 2*len(f) + 1
    if e > unit >> 4:
        return False
    g = [rescale(z, s+scale*j) for j, z in enumerate(f)]
    rounds = (log+4).bit_length()
    for j in range(rounds+1):
        total = weight(g)
        if peak(g[0]) > total - norm(g[0]) + e:
            return True
        if j == rounds or total.bit_length() > bits + degree + 4*(log+6)+8:
            break
        e = (mul(2*total+e, e) >> bits) + 2*len(f)+1
        if e > unit >> 4:
            break
        g = _graeffe(g, bits, convolution)
    return False


def twiddles(n: int, bits: int) -> list[Point]:
    """All positive powers of one primitive root with fixed absolute error.

    First-quadrant half angles use integer sqrt and sin(t)/(2*cos(t/2)).
    An odd site has one more rounded multiplication than an even site.
    """
    if n < 4 or n & (n-1):
        raise ValueError("expected a power-of-two order >= 4")
    unit = 1 << bits
    step = 0, unit
    w = [(unit, 0), step, (-unit, 0), (0, -unit)]
    while len(w) < n:
        x = isqrt((unit+step[0]) << (bits-1))
        step = (x, div(step[1] << bits, 2*x))
        w = [t for v in w for t in (v, times(v, step, bits))]
    return w


def transform(data, w, bits):
    """Unnormalized, positive-sign radix-two DFT on a common grid."""
    x = list(data)
    n = len(x)
    j = 0
    for i in range(1, n):
        mask = n//2
        while j & mask:
            j ^= mask
            mask >>= 1
        j ^= mask
        if i < j:
            x[i], x[j] = x[j], x[i]
    h = 1
    while h < n:
        step = n//(2*h)
        for i in range(0, n, 2*h):
            for k in range(h):
                a, b = x[i+k]
                c, d = times(x[i+k+h], w[k*step], bits)
                x[i+k], x[i+k+h] = (a+c, b+d), (a-c, b-d)
        h *= 2
    return x
