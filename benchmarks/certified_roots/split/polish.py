"""Finite-size shortcuts for the local factorizer.

All candidates are untrusted. Only the weighted whole-product test below
can approve the list. This makes the optional native helper dispensable.
"""
from functools import lru_cache
from pathlib import Path

import numpy as np
from flint import acb, acb_poly, arb, ctx

from recovery import LIBEXT, Library
from .local import compose, exponent, mass, two


@lru_cache(maxsize=1)
def _proposals():
    name = Path(__file__).resolve().parents[3] / "build" / ("libpolyroots_check." + LIBEXT)
    try:
        return Library(name, bounded=True)
    except (OSError, AttributeError):
        return None


def _seed(f, size):
    """One call to the finite binary64 proposal engine on a scaled row."""
    kernel = _proposals()
    if kernel is None:
        return None
    c = np.array([complex(z * two(-size)) for z in f.coeffs()])
    if not np.all(np.isfinite(c)) or abs(c[0]) < 2.0**-450 or abs(c[-1]) < 2.0**-450:
        return None
    if not c.imag.any():
        c = np.ascontiguousarray(c.real)
    status, roots, _, _ = kernel.solve(c)
    if status or not np.all(np.isfinite(roots)):
        return None
    return list(map(acb, roots))


def _circular(f):
    """Try one translated power with a constant change.

    This includes powers, binomials and all linear and quadratic models.
    It can seed iterations even when equality fails after a second shift.
    """
    m = f.degree()
    c = (-f[m - 1] / (m * f[m])).mid()
    u = acb_poly([-c, 1]) ** m
    # Skip the polygon for a visibly unrelated row.
    if m > 2 and mass((f - u * f[m]).right_shift(1)) > mass(f) * two(-24):
        return None
    offset = (-(f(c) / f[m])).mid()
    if offset.is_zero():
        return [c] * m
    rad = offset.root(m).mid()
    sine, cosine = (arb(2) / m).sin_cos_pi()
    direction = acb(cosine, sine).mid()
    ans = []
    for _ in range(m):
        ans.append((c + rad).mid())
        rad = (rad * direction).mid()
    return ans


def _translated(row):
    """Center on the mean and balance endpoint magnitudes before rounding.

    Even the exact coefficients of a high power rounded to binary64 can
    define tightly grouped but distinct roots. The translated polynomial
    may retain much more information than a direct binary64 projection.
    """
    m = row.degree()
    center = (-row[m - 1] / (m * row[m])).mid()
    if center.is_zero():
        return None, 0
    g = compose(row, center, arb(1))
    if g[0].contains(0):
        return None, 0
    e = (exponent(g[0].abs_upper()) - exponent(g[m].abs_upper()) + m // 2) // m
    if abs(e) > 512:
        return None, 0
    scale = two(e)
    f = acb_poly([(z * two(e * j)).mid() for j, z in enumerate(g.coeffs())])
    x = _seed(f, exponent(mass(f)))
    if x is None:
        return None, 0
    extra = m * (max(0, -e) + max(0, exponent(center.abs_upper())))
    return [(center + z * scale).mid() for z in x], extra


def _verify(f, roots, radius, bits):
    if len(roots) != f.degree() or not all(z.is_finite() and z.is_exact() for z in roots):
        return False
    return mass(f - acb_poly.from_roots(roots) * f[f.degree()], radius) <= two(-bits)


def _spread(f, roots, method, budget, guard, stats):
    """Move poor but distinct seeds toward separate attraction regions.

    For W = product(X - z_j), W''(z_i)/(2 W'(z_i)) is the repulsion
    sum. It uses the same evaluation tree as the two polynomial rows.
    We discard every internal radius and rely on the final product test.
    """
    k = f.degree()
    with ctx.workprec(min(budget, 128 + 4 * k + guard)):
        df = f.derivative()
        for _ in range(4 * k.bit_length() + 4):
            values = f.evaluate(roots, algorithm=method)
            slopes = df.evaluate(roots, algorithm=method)
            if any(not z.is_finite() for z in values + slopes):
                return None
            if all(
                a.mid().abs_upper() <= b.mid().abs_upper() * two(-22)
                for a, b in zip(values, slopes)
            ):
                return roots
            w = acb_poly.from_roots(roots).derivative()
            wp = w.derivative()
            v = w.evaluate(roots, algorithm=method)
            vp = wp.evaluate(roots, algorithm=method)
            updated = []
            for z, y, d, m, h in zip(roots, values, slopes, v, vp):
                if not m.is_finite() or m.mid().is_zero() or not h.is_finite():
                    return None
                a = y.mid()
                b = (d.mid() - a * h.mid() / (2 * m.mid())).mid()
                if b.is_zero() or not b.is_finite():
                    return None
                x = (z - a / b).mid()
                if not x.is_finite() or x.abs_upper() > two(1024):
                    return None
                updated.append(x)
            stats.aberth += 1
            roots = updated
    return None


def _refine(f, roots, radius, bits, budget, stats, guard):
    """Simultaneous Newton iteration with growing precision.

    The midpoint divisions here are proposals, including when the input
    balls have grown through cancellation in multipoint evaluation.
    """
    df = f.derivative()
    # An outlying proposal can make the multipoint remainder tree lose
    # precision even at the other nodes. Bound the Horner alternative to
    # small degrees, where the cost is much less than a failed factorization.
    wide = f.degree() <= 256 and any(z.abs_upper() > 8 for z in roots)
    method = "iter" if f.degree() <= 64 or wide else "fast"
    extra = 64 + guard + f.degree() * (4 if method == "fast" else 1)
    # Limit the amount spent on a failed seed. Ordinary well-separated
    # roots gain roughly twice as many correct bits in each round.
    steps = 0
    current = 64
    while steps < budget.bit_length() + 2:
        with ctx.workprec(min(budget, 2 * current + extra)):
            values = f.evaluate(roots, algorithm=method)
            slopes = df.evaluate(roots, algorithm=method)
            if any(not b.is_finite() or b.mid().is_zero() for b in slopes):
                return None
            new = [(z - a.mid() / b.mid()).mid() for z, a, b in zip(roots, values, slopes)]
            stats.newton += 1
            if any(not z.is_finite() or z.abs_upper() > two(1024) for z in new):
                return None
            if steps == 0 and any((x - y).abs_upper() > two(-16) for x, y in zip(new, roots)):
                with ctx.workprec(budget):
                    roots = _spread(f, roots, method, budget, guard, stats)
                if roots is None:
                    return None
                steps += 1
                current *= 2
                continue
            if ctx.prec == budget:
                if _verify(f, new, radius, bits):
                    return new
                if all(x == y for x, y in zip(roots, new)):
                    return None
        roots = new
        steps += 1
        current *= 2
    return None


def polish(f, radius, bits, size, stats):
    """Return all zeros of a verified nearby polynomial, or decline."""
    k = f.degree()
    offset = next(i for i, z in enumerate(f.coeffs()) if not z.is_zero())
    if offset == k:
        return [acb(0)] * k
    row = f.right_shift(offset)
    target = bits + offset * (int(radius) - 1).bit_length()
    budget = 2 * (bits + size + k * ((int(radius) - 1).bit_length() + 10)) + 160
    stats.max_bits = max(stats.max_bits, budget)
    with ctx.workprec(budget):
        for source in ("polygon", "reciprocal", "native", "translated"):
            guard = 0
            if source == "translated":
                roots, guard = _translated(row)
            elif source == "native":
                roots = _seed(row, size)
            elif source == "reciprocal":
                if row.degree() <= 2:
                    continue
                inv = _circular(acb_poly(row.coeffs()[::-1]))
                if inv is None or any(z.is_zero() for z in inv):
                    continue
                roots = [(1 / z).mid() for z in inv]
            else:
                roots = _circular(row)
            if roots is None or not all(z.is_finite() for z in roots):
                continue
            stats.proposals += 1
            if not _verify(row, roots, radius, target):
                roots = _refine(row, roots, radius, target, budget, stats, guard)
            if roots is not None:
                # The omitted X^offset factors are restored exactly.
                return [acb(0)] * offset + roots
    return None
