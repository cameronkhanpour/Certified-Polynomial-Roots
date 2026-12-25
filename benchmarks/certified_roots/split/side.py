"""Root counts for the ends of a two-band polynomial without replacing factors.

Along the circle solutions the logarithm has derivative bounded by a cutoff.
A certified end disk with derivative above this cutoff can therefore never
use up one of the circle solutions, even if the radial ranges overlap.
"""

from __future__ import annotations

from flint import acb, acb_poly, arb

from .local import Retry, exponent, mass, two


def _correct(h, g, m, x, k, bits):
    """Isolate k zeros of h + X^m g near a k-fold zero x of h, inside |X|<1.

    Try to capture all k without distinguishing them. For a single
    poorly separated zero, polish at most twelve times and require
    linear dominance for the true sparse polynomial.
    """
    z = x.mid()
    if not (z.abs_lower() > 0 and z.abs_upper() < 1):
        raise Retry("bad side seed")
    radius = two(exponent(z.abs_upper()) - bits)
    s = z.abs_upper() + radius
    if s < 1:
        t = h(acb_poly([z, radius]))
        other = sum(t[j].abs_upper() for j in range(len(t)) if j != k)
        if t[k].abs_lower() > other + s**m * mass(g):
            return z + acb(arb(0, radius), arb(0, radius))
    if k != 1:
        raise Retry("unresolved multiple side disk")
    dh, dg = h.derivative(), g.derivative()
    degree = m + g.degree()
    majorant = (mass(h) + mass(g)) * degree**2
    for _ in range(12):
        if not (z.abs_lower() > 0 and z.abs_upper() < 1):
            break
        power = z**m
        f = h(z) + power * g(z)
        df = dh(z) + power * (dg(z) + m * g(z) / z)
        if not df.abs_lower() > 0:
            break
        radius = two(exponent(z.abs_upper()) - bits)
        if z.abs_upper() + radius < 1 and (
            f.abs_upper() + majorant * radius**2 < radius * df.abs_lower()
        ):
            return z + acb(arb(0, radius), arb(0, radius))
        z = (z - f / df).mid()
    raise Retry("unresolved side disk")


def _separate(z, seed, k, factors, n, shift):
    """Lower bound for |zL'(z)| with the nearest pole taken separately."""
    distance = (z - seed).abs_upper()
    if not distance > 0:
        raise Retry("unresolved side pole")
    lower = k * z.abs_lower() / distance - abs(n - shift)
    for row in factors:
        for root in row:
            if root is seed:
                continue
            sep = (z - root).abs_lower()
            if not sep > 0:
                raise Retry("multiple short poles in a side disk")
            lower -= z.abs_upper() / sep
    if not 2 * lower > n:
        raise Retry("unseparated side and middle derivatives")
    return lower.lower()


def isolate(bands, factors, roots, n, precision):
    """A pair of short lists of enclosures for the full polynomial."""
    groups = []
    threshold = arb(8 * n)
    for outer, seeds in enumerate(roots):
        h, g = bands.low, bands.high
        m = bands.shift
        if outer:
            m += g.degree() - h.degree()
            h, g = (acb_poly(list(reversed(f.coeffs()))) for f in (g, h))
        done = []
        i = 0
        while i < len(seeds):
            seed = seeds[i]
            j = i + 1
            while j < len(seeds) and seeds[j] is seed:
                j += 1
            k = j - i
            z = _correct(h, g, m, 1 / seed if outer else seed, k, precision)
            if outer:
                z = 1 / z
            if not (z.abs_lower() > 1 if outer else z.abs_upper() < 1):
                raise Retry("side disk touches unit circle")
            if any(z.overlaps(prev) for prev in done):
                raise Retry("overlapping side disks")
            threshold = min(threshold, _separate(z, seed, k, factors, n, bands.shift))
            done.extend([z] * k)
            i = j
        groups.append(tuple(done))
    return groups, threshold
