"""Small-polynomial factorization for the baseline split experiment.

The core uses polynomial arithmetic. A bounded proposal can seed a
Newton shortcut at small sizes. A successful factorization requires an
outward error bound on the complete local polynomial.
"""
from __future__ import annotations

from dataclasses import dataclass
from math import isqrt
from threading import RLock

from flint import acb, acb_poly, acb_series, arb, ctx

# python-flint has a process-wide precision context.
precision_lock = RLock()


@dataclass
class Stats:
    charts: int = 0
    shifts: int = 0
    samples: int = 0
    contours: int = 0
    squares: int = 0
    splits: int = 0
    balanced: int = 0
    medians: int = 0
    moved: int = 0
    compressed: int = 0
    factors: int = 0
    retries: int = 0
    max_bits: int = 0
    proposals: int = 0
    newton: int = 0
    aberth: int = 0
    shortcuts: int = 0
    candidates: int = 0
    witnesses: int = 0
    duplicates: int = 0


class Retry(ArithmeticError):
    """A heuristic failed or its outward error check was inconclusive."""


def two(e):
    return arb((1, int(e)))


def exponent(x):
    """Return an integer strictly above log2(abs(x)) for a nonzero exact arb."""
    a, b = x.man_exp()
    if not a:
        raise Retry("unexpected zero")
    return int(b) + a.bit_length()


def mass(f, radius=1):
    total = arb(0)
    for z in reversed(f.coeffs()):
        total = total * radius + z.abs_upper()
    if not total.is_finite():
        raise Retry("nonfinite coefficient sum")
    return total.upper()


def mid(f):
    return acb_poly([z.mid() for z in f.coeffs()])


def compose(f, c, r):
    return f(acb_poly([c, r]))


def product(rows):
    rows = list(rows)
    if not rows:
        return acb_poly([1])
    while len(rows) > 1:
        pairs = [x * y for x, y in zip(rows[::2], rows[1::2])]
        if len(rows) % 2:
            pairs.append(rows[-1])
        rows = pairs
    return rows[0]


def _normalize(f):
    norm = max((z.abs_upper() for z in f.coeffs()), default=arb(0))
    if not norm.is_finite() or norm.is_zero():
        raise Retry("zero or nonfinite Graeffe row")
    scale = two(1 - exponent(norm))
    return mid(f * scale), scale


def _square(f):
    a = f.coeffs()
    even = acb_poly(a[::2])
    odd = acb_poly(a[1::2])
    return _normalize(even * even - (odd * odd).left_shift(1))


def _largest(f):
    v = [z.abs_upper() for z in f.coeffs()]
    k = max(range(len(v)), key=v.__getitem__)
    others = sum(v[:k] + v[k + 1 :], arb(0))
    return k, others


def _gap_rounds(k, ratio):
    # ratio bounds the test radius divided by the allowed radial slack.
    return max(2, exponent((ratio * (64 * (k + 1) ** 2)).upper()) + 1)


def _count(f, c, r, slack, stats):
    stats.contours += 1
    g, _ = _normalize(compose(f, c, r))
    rounds = _gap_rounds(f.degree(), r / slack)
    for i in range(rounds + 1):
        k, tail = _largest(g)
        if tail < arb(1) / 4:
            return k, True
        if i != rounds:
            g, _ = _square(g)
            stats.squares += 1
    return k, False


def _gap(f, center, a, b, stats):
    """Find a contour in [a,b]. Ambiguous counts need only obey radial slack."""
    k = f.degree()
    for _ in range(k.bit_length() + 1):
        h = (b - a) / 16
        r = a + 8 * h
        count, clear = _count(f, center, r, h, stats)
        if clear:
            return center, r, count
        q0, q1, q2, q3 = (_count(f, center, a + j * h, h, stats)[0] for j in (2, 6, 10, 14))
        if not q0 <= q1 <= q2 <= q3:
            raise Retry("inconsistent contour counts")
        a = a + (3 if q1 - q0 <= q3 - q2 else 11) * h
        b = a + 2 * h
    raise Retry("no clear contour")


def _small(f, p, stats):
    k = f.degree()
    mean = (-f[k - 1] / k).mid()
    centered = mid(compose(f, mean, arb(1)))
    delta = two(-p)
    if centered[0].abs_upper() < delta / 2:
        f = mid(f + acb_poly([delta]))
        centered = mid(compose(f, mean, arb(1)))
        stats.moved += 1
    e = max(
        (exponent((centered[k - j].abs_upper() + delta / 8).upper()) + j - 1) // j
        for j in range(1, k + 1)
    )
    s = two(e)
    r = 32 * k * s
    for axis in (1, -1, acb(0, 1), acb(0, -1)):
        c = mean + axis * r
        result = _gap(f, c, r - s / (8 * k), r - s / (16 * k), stats)
        if 0 < result[-1] < k:
            return f, result
    raise Retry("failed to split a centered row")


def _divisor(m):
    """Use a single balance ratio throughout a factorization, proxies included."""
    return 1 << max(6, isqrt(max(0, (m - 1).bit_length() - 1)) + 1)


def _median(f, bits, divisor, threshold, stats):
    """Coordinate median of a verified scaled high derivative.

    The coefficient factor at offset i is binomial(h,i) / binomial(k,i)
    times 4^-i. A shift of the constant coefficient has no effect here.
    """
    k = f.degree()
    h = (k + divisor - 1) // divisor
    if not 0 < h < k:
        raise Retry("invalid degree for derivative localization")
    factor = arb(1)
    q = [acb(1)]
    for i in range(h):
        factor *= arb(h - i) / (4 * (k - i))
        q.append(f[k - 1 - i] * factor)
    q = acb_poly(q[::-1])
    roots = _monic(mid(q), bits, stats, threshold=threshold, divisor=divisor)
    if not mass(q - acb_poly.from_roots(roots)) <= two(-bits):
        raise Retry("high derivative enclosure")
    stats.medians += 1
    x = sorted(z.real for z in roots)[h // 2]
    y = sorted(z.imag for z in roots)[h // 2]
    return acb(x, y) * 4


def _radius(f, z, depth, need, stats):
    """Find a balanced cut or a small enclosing disk by dyadic bisection."""
    k = f.degree()
    lo, hi = -depth - 1, 5
    while hi - lo > 1:
        e = (lo + hi) // 2
        gap = _gap(f, z, two(e), two(e + 1), stats)
        if need <= gap[2] <= k - need:
            return gap, None
        if gap[2] > k - need:
            hi = e
        else:
            lo = e
    return None, two(hi + 1)


def _balanced(f, p, stats, bits, threshold, divisor):
    k = f.degree()
    depth = 3 * ((p + k - 1) // k + 10)
    need = (k + 32 * divisor - 1) // (32 * divisor)
    proxy = _median(f, bits, divisor, threshold, stats)
    # Four disks of radii between 23/32 and 3/4 cover the square.
    # The loop allows at most 12 * k.bit_length() + 128 contractions per pass.
    corners = (acb(1, 1), acb(-1, 1), acb(-1, -1), acb(1, -1))
    for move in (0, 1):
        g = mid(f + acb_poly([two(-p)])) if move else f
        if move:
            stats.moved += 1
        z = proxy
        found, radius = _radius(g, z, depth, need, stats)
        if found is not None:
            return g, found
        for _ in range(12 * k.bit_length() + 128):
            if radius <= two(-depth - 1):
                break
            for phase in corners:
                c = (z + phase * (radius / 2)).mid()
                gap = _gap(g, c, radius * (arb(23) / 32), radius * (arb(3) / 4), stats)
                if need <= gap[2] <= k - need:
                    return g, gap
                if gap[2] > k - need:
                    z = c
                    radius *= arb(3) / 4
                    break
            else:
                raise Retry("no covering disk")
    raise Retry("neither constant gave a balanced cut")


def _find(f, p, threshold, stats, bits, divisor):
    k = f.degree()
    # Try a few inexpensive contours before the guaranteed construction.
    # In particular, split roughly symmetrically on near-circular data.
    need = (k + 32 * divisor - 1) // (32 * divisor) if k > threshold else 1
    for c, r in ((0, 1), (1, 1), (acb(0, 1), 1), (0, arb("0.5"))):
        count, clear = _count(f, acb(c), arb(r), two(-6), stats)
        if clear and need <= count <= k - need:
            return f, (acb(c), arb(r), count)
    if k > threshold:
        return _balanced(f, p, stats, bits, threshold, divisor)
    return _small(f, p, stats)


def _expand(f):
    row = [acb(0)] * (2 * f.length() - 1)
    row[::2] = f.coeffs()
    return acb_poly(row)


def _inverse_window(rows, g, k, inside, *, negative):
    """Return the needed Laurent coefficients and the offset of exponent zero.

    For a negative window [-k-t,-1], only [-k-floor(t/2),-1] in
    the next squared variable can contribute. The symmetric control
    retains [-2k,2k] at every level.
    """
    offset = k+(inside >> len(rows)) if negative else 2*k
    inv = acb_poly([1 / g[inside]]).left_shift(offset-inside)
    for i in range(len(rows)-1, -1, -1):
        row, scale = rows[i]
        new = k+(inside >> i) if negative else 2*k
        size = new if negative else 4*k+1
        neg = acb_poly([(-z if j & 1 else z) for j, z in enumerate(row.coeffs())])
        v = (_expand(inv) * neg).right_shift(2*offset-new).truncate(size)
        inv = mid(v * scale)
        offset = new
    return inv, offset


def _descend(f, gap, p, stats, *, linear_guard=False, negative=False):
    """Compute the central Laurent window of 1/f by reversing root squaring."""
    c, r, inside = gap
    k = f.degree()
    g, _ = _normalize(compose(f, c, r))
    derivative = g.derivative()
    rows = []
    # A successful coarse count can be followed by a smaller actual gap.
    # The number of squarings remains logarithmic in degree and target.
    limit = 12 * k.bit_length() + 2 * p.bit_length() + 48
    extra = 24 * (k + 1)
    if not linear_guard:
        extra *= (p + 1).bit_length()
    goal = p + (extra if ctx.prec >= 4 * p else 2 * k + 48)
    for _ in range(limit):
        i, tail = _largest(g)
        if i == inside and tail < two(-goal):
            break
        sq, scale = _square(g)
        stats.squares += 1
        rows.append((g, scale))
        g = sq
    else:
        raise Retry("insufficient separation after Graeffe")
    inv, offset = _inverse_window(rows, g, k, inside, negative=negative)
    sums = derivative * inv
    if not abs(sums[offset-1].mid() - inside) < arb("0.25"):
        raise Retry("inconsistent Laurent count")
    log_inside = [acb(0)] + [(-sums[offset-j-1] / j).mid() for j in range(1, inside+1)]
    old_cap = ctx.cap
    try:
        ctx.cap = inside + 1
        rev = acb_series(log_inside, inside + 1).exp()
        # In x-coordinates the factor is sum_j rev[j] * r^j * (x-c)^(h-j).
        row = [acb(1)]
        power = arb(1)
        for j in range(1, inside + 1):
            power *= r
            row.append((rev[j] * power).mid())
        left = mid(compose(acb_poly(row[::-1]), -c, arb(1)))
    finally:
        ctx.cap = old_cap
    right = mid(f // left)
    if left.degree() != inside or right.degree() != k - inside:
        raise Retry("wrong child degree")
    if not mass(f - left * right) <= two(-p):
        raise Retry("split residual")
    return left, right


def _monic(f, bits, stats, *, compress=True, threshold=None, fast=False, divisor=None):
    """Factor a bounded, approximately monic row. Check every local split."""
    m = f.degree()
    p = (bits + 3 * m + 12) if fast else 8 * bits
    if divisor is None:
        divisor = _divisor(m)
    if threshold is None:
        threshold = 32 * divisor
    todo = [f]
    ans = []
    while todo:
        row = todo.pop()
        k = row.degree()
        if k == 1:
            ans.append(-row[0])
            continue
        if compress:
            center = (-row[k - 1] / k).mid()
            if mass(row - acb_poly([-center, 1]) ** k) <= two(-p):
                ans.extend([center] * k)
                stats.compressed += 1
                continue
        shifted, gap = _find(row, p, threshold, stats, bits, divisor)
        left, right = _descend(shifted, gap, p, stats)
        stats.splits += 1
        stats.balanced += int(k <= 32 * divisor * min(left.degree(), right.degree()))
        todo.extend((left, right))
    if len(ans) != m or not mass(f - acb_poly.from_roots(ans)) <= two(-bits):
        raise Retry("monic product residual")
    return ans


def _anchor(f):
    m = f.degree()
    scale = 32 * m * m
    # A Gaussian integer selected on an approximate circle.  The independent
    # size test below is sufficient even if a twiddle rounds differently.
    pts = []
    with ctx.workprec(64 + 4 * m.bit_length()):
        for j in range(m + 1):
            sine, cosine = (arb(2 * j) / (m + 1)).sin_cos_pi()
            pts.append(
                acb(
                    (scale * cosine + arb("0.5")).mid().floor(),
                    (scale * sine + arb("0.5")).mid().floor(),
                )
            )
    values = f.evaluate(pts, algorithm="fast")
    j = max(range(m + 1), key=lambda i: values[i].abs_lower())
    w = max(z.abs_upper() * scale**i for i, z in enumerate(f.coeffs()))
    if not values[j].abs_lower() > w / 2:
        raise Retry("anchor values lack precision")
    return pts[j]


def _project(f, radius, bits, stats, compress, threshold, fast=False):
    """All finite roots of one approximate product, returned as balls.

    For a nonzero polynomial, omitted factors are constant. Postchecking
    the product covers the map, all shifts, roots and reciprocal conversions.
    """
    m = f.degree()
    c = _anchor(f)
    translated = compose(f, c, arb(1))
    leading = translated[0]
    if leading.contains(0):
        raise Retry("vanishing projective normalization")
    rev = [(translated[m - j] / leading).mid() for j in range(m)] + [acb(1)]
    target = (
        bits
        + max(0, exponent(leading.abs_upper()))
        + m * exponent((c.abs_upper() + radius).upper())
        + m * (m + 1).bit_length()
        + 40
    )
    u = _monic(acb_poly(rev), target, stats, compress=compress, threshold=threshold, fast=fast)
    factors = product(acb_poly([1 + z * c, -z]) for z in u)
    if not mass(f - factors * leading, radius) <= two(-bits):
        raise Retry("projective product residual")
    return [c + 1 / z for z in u if not z.is_zero()]


def _direct(f, radius, bits, stats, compress, threshold):
    """A power-of-two scaling saves the projective round trip for moderate roots."""
    k = f.degree()
    a = f[k]
    e = 0
    for j in range(1, k + 1):
        if not f[k - j].is_zero():
            v = (f[k - j] / a).abs_upper()
            e = max(e, (exponent(v) + j - 1) // j)
    if e > 8:
        raise Retry("large direct root bound")
    e += 1
    g = acb_poly([(f[j] / a * two(e * (j - k))).mid() for j in range(k)] + [acb(1)])
    target = bits + max(0, exponent(a.abs_upper())) + max(e, exponent(radius)) * k + 12
    roots = _monic(g, target, stats, compress=compress, threshold=threshold, fast=True)
    z = [x * two(e) for x in roots]
    if not mass(f - acb_poly.from_roots(z) * a, radius) <= two(-bits):
        raise Retry("direct product residual")
    return z


def local_factors(f, radius, bits, stats, *, compress=True, threshold=None, accelerate=True):
    """Return enclosures of zeros of a polynomial within 2^-bits in weighted l1.

    The input f has exact dyadic coefficients.  A constant or zero row has
    no candidates.  The caller handles that case separately for selection.
    """
    k = f.degree()
    if k < 1:
        return []
    if not all(z.is_exact() and z.is_finite() for z in f.coeffs()):
        raise ValueError("local factors require an exact finite row")
    if radius < 1 or bits < 1:
        raise ValueError("invalid factorization radius or precision")
    with precision_lock:
        size = max(1, exponent(mass(f)))
        if accelerate and k <= 2048:
            from .polish import polish

            try:
                roots = polish(f, radius, bits, size, stats)
            except Retry:
                roots = None
            if roots is not None:
                stats.shortcuts += 1
                stats.factors += k
                return roots
    height = max(
        max(0, -int(part.man_exp()[1]))
        for z in f.coeffs()
        for part in (z.real, z.imag)
        if not part.is_zero()
    )
    width = bits + size + height + (k + 1) * (2 * k.bit_length() + int(radius).bit_length() + 12)
    with precision_lock:
        fast = 2 * (bits + size + k * (int(radius).bit_length() + 12)) + 144
        for fn, prec in (
            (_direct, fast),
            (_project, 3 * width + 128),
            (_project, 12 * width + 128),
            (_project, 128 * width * (width.bit_length() + 1) ** 2),
        ):
            stats.max_bits = max(stats.max_bits, prec)
            with ctx.workprec(prec):
                try:
                    ans = (
                        fn(f, arb(radius), bits, stats, compress, threshold)
                        if fn == _direct
                        else fn(
                            f,
                            arb(radius),
                            bits,
                            stats,
                            compress,
                            threshold,
                            fast=(prec == 3 * width + 128),
                        )
                    )
                    stats.factors += k
                    return ans
                except Retry as exc:
                    last = exc
                    stats.retries += 1
    raise Retry(f"local factorization failed at degree {k}: {last}")
