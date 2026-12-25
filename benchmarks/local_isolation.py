"""Finite small-degree integer isolation for the local map experiments.

Candidate generation uses scaled companion problems, with separate scales
for clusters. The returned enclosures use the full integer polynomial and
a count by degree. No complexity assertion about this proposal mechanism.
"""
import numpy as np
from flint import acb, acb_poly, arb, ctx

from annular import _exponent, _two


def _newton(f, x, goal):
    df = f.derivative()
    x = x.mid()
    for _ in range(16+ctx.prec.bit_length()):
        v, d = f(x), df(x)
        if d.contains(0):
            break
        u = (x-v/d).mid()
        if not u.is_finite():
            break
        if (u-x).abs_upper() < goal:
            return u
        x = u
    return x


def _groups(z, cutoff):
    """Connected components at a small distance on the scaled plane."""
    todo = set(range(len(z)))
    while todo:
        group = [todo.pop()]
        for i in group:
            near = [j for j in todo if abs(z[i]-z[j]) < cutoff]
            group.extend(near)
            todo.difference_update(near)
        yield group


def _polish(q, seeds, scale, high):
    """Shrink spurious clusters from an ill-conditioned companion solve."""
    with ctx.workprec(256):
        f = acb_poly([c*_two((k-len(seeds))*scale-high)
                      for k, c in enumerate(q.coeffs())])
        df = f.derivative()
        z = [acb(complex(u)) for u in seeds]
        for _ in range(32):
            next_z = z.copy()
            for i, u in enumerate(z):
                v = f(u)
                if v.contains(0):
                    continue
                repulsion = sum(1/(u-w) for j, w in enumerate(z) if i != j and u != w)
                den = df(u)-v*repulsion
                if den.is_finite() and not den.contains(0):
                    next_z[i] = (u-v/den).mid()
            z = next_z
        return [complex(u) for u in z]


def _propose(p, m, center, goal, cutoff, centered=False):
    if m == 1:
        yield _newton(p, center, goal)
        return
    # Estimate a common center by Newton on the (m-1)st derivative.
    # Only proposals use this estimate. All counts concern p itself.
    if centered:
        f = p
        for _ in range(m-1):
            f = f.derivative()
        center = _newton(f, center, goal)
    q = p(acb_poly([center, 1]))
    if q[m].contains(0):
        raise ArithmeticError("uncertain cluster scale")
    levels = {k: _exponent(q[k].abs_upper()) for k in range(m+1) if not q[k].is_zero()}
    high = levels[m]
    scales = [(v-high+m-k-1)//(m-k) for k, v in levels.items() if k < m]
    if not scales:
        raise ArithmeticError("zero translated polynomial")
    scale = max(scales)
    factor = _two(scale)
    a = [complex(q[k]*_two((k-m)*scale-high)) for k in range(m, -1, -1)]
    seeds = np.roots(a)
    if cutoff < 0:
        seeds = _polish(q, seeds, scale, high)
    for g in _groups(seeds, abs(cutoff)):
        if len(g) == m and centered:
            raise ArithmeticError("unresolved proposals")
        mean = acb(complex(sum(seeds[k] for k in g)/len(g)))
        c = (center+factor*mean).mid()
        yield from _propose(p, len(g), c, goal, cutoff, True)


def _certify(p, centers, radius):
    balls = []
    for z in centers:
        shift = p(acb_poly([z, 1]))
        v = shift[0].abs_upper()
        t = radius*radius
        for k in range(2, len(shift)):
            v += shift[k].abs_upper()*t
            t *= radius
        if not v < shift[1].abs_lower()*radius:
            raise ArithmeticError("unconfirmed local root")
        b = arb(0, radius)
        r = z+acb(b, b)
        if any(r.overlaps(u) for u in balls):
            raise ArithmeticError("overlapping local disks")
        balls.append(r)
    if len(balls) != p.degree():
        raise ArithmeticError("incomplete list")
    return balls


def _factor(poly, precision):
    # Raise the working precision when translation cancels many bits.
    height = poly.height_bits()
    start = max(128, precision+64, height+32)
    for mult in (1, 2, 4, 8):
        with ctx.workprec(mult*start):
            f = acb_poly(poly)
            # Extra precision shrinks the disks even for parameters
            # whose images are ill-conditioned at the first attempt.
            rad = _two(-precision-8-(mult-1)*start//4)
            for cutoff in (.01, -1.e-3):
                try:
                    z = list(_propose(f, f.degree(), acb(0), rad/16, cutoff))
                    return _certify(f, z, rad)
                except (ArithmeticError, np.linalg.LinAlgError):
                    pass
    raise ArithmeticError("local integer isolation inconclusive")


def isolate(poly):
    """Enclose each distinct root, including roots of repeated factors."""
    if poly.degree() < 1:
        return []
    _, factors = poly.factor_squarefree()
    for mult in (1, 2, 4, 8):
        roots = []
        for factor, _ in factors:
            if not factor[0]:
                roots.append(acb(0))
                factor = type(poly)(factor.coeffs()[1:])
            if factor.degree() > 0:
                roots.extend(_factor(factor, mult*ctx.prec))
        # Each factor was certified separately. Require disjoint balls
        # also across different multiplicities and the origin.
        if all(not z.overlaps(w) for i, z in enumerate(roots) for w in roots[:i]):
            return roots
    raise ArithmeticError("unresolved separation between factors")
