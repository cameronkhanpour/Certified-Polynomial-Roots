"""Small reference for the deterministic bit bound.

Use solve_local on small inputs only. This independent reference uses
FLINT integer-polynomial isolation and interval evaluation. The work
bounds in Theorem 4.1 concern the multiscale recovery construction.
"""
from dataclasses import dataclass, replace
import math

from flint import acb, acb_poly, arb, ctx, fmpz_poly

from annular import (AnnularRoots, _Centers, _model_budget, _moments,
                     _propose, _two, _window)
from chart_cover import cover, heights
from local_isolation import isolate as _isolate
from perturbation import grouped_support
from regularize import Selection, Step, _Grid, _screen


@dataclass
class LocalStats(Selection):
    total_degree: int = 0


def plan(n, bits, span=None, *, grid_bits=None):
    """Concrete sufficient budgets. Optional small span for controls."""
    if n < 1 or not isinstance(bits, int) or bits < 1:
        raise ValueError("expected positive degree and precision")
    t = n.bit_length()
    if span is None:
        # Binary64 input. tau <= 1074.
        span = 1 << (64+53+bits+t+11-1).bit_length()
    if not isinstance(span, int) or span < 1 or span & (span-1):
        raise ValueError("span must be a power of two")
    c = t+2*span+2*span.bit_length()+8
    signal = t+2*span+11
    grid = t+36 if grid_bits is None else grid_bits
    steps = [Step(bits+2+i*(grid+2*signal+2*c+16), grid, signal, c) for i in range(2)]
    j = steps[1].distance+signal+9
    m = j+c+2*t+4*span+20
    accuracy = m+j+2*span+20
    height = accuracy+8*span+t+10
    work = _model_budget(t, span, m, accuracy, c)
    # The factorial test suffices in place of the larger 16(H+s) cap.
    return (replace(work, degree=work.degree+work.degree % 2, height=height,
                    precision=accuracy+4*span+2*t+160), steps)


def degree(band, work):
    """Total degree allowance, summed over all angles in this bucket."""
    if band.scale <= 1:
        return 2*((band.hi-band.lo+1)//2)
    return 4*band.scale*work.degree


def _floor(x, exponent):
    a, b = x.mid().man_exp()
    shift = int(b)+exponent
    if a == 0:
        return 0
    if shift >= 0:
        return int(a) << shift
    if -shift > abs(int(a)).bit_length():
        return -1 if a < 0 else 0
    return int(a) >> -shift


@dataclass(frozen=True)
class _Model:
    x: fmpz_poly
    y: fmpz_poly
    shift: int

    def poly(self):
        return acb_poly([acb(arb((int(self.x[k]), -self.shift)),
                             arb((int(self.y[k]), -self.shift)))
                         for k in range(max(len(self.x), len(self.y)))])

    def norm(self):
        # Coefficient conjugation, not conjugation of the variable.
        return self.x*self.x+self.y*self.y


def _round(jet, work, role=None):
    """Prescribe low bits at the prime (1+i) only during selection."""
    d = len(jet)-1
    assert d >= 2 and d % 2 == 0
    shift = work.accuracy+d.bit_length()+8
    re, im, err, curv = [], [], arb(0), arb(0)
    for k, c in enumerate(jet):
        x, y = _floor(c.real, shift), _floor(c.imag, shift)
        if role is not None:
            bit = int(k == 0 or (role == "B" and k in (1, d)))
            x += (x+y+bit) % 2
        z = acb(arb((x, -shift)), arb((y, -shift)))
        err += (c-z).abs_upper()
        curv += (k*(k-1))*z.abs_upper()
        re.append(x)
        im.append(y)
    if not (err < _two(-work.accuracy-1) and curv <= _two(work.curvature)):
        raise ArithmeticError("unresolved grid rounding")
    return _Model(fmpz_poly(re), fmpz_poly(im), shift)


def _jets(q, y, band, work, support=None):
    """List of angular jets, or a single rescaled monomial window."""
    if band.scale > 1:
        c, x = _window(q, y, band)
        if support is not None:
            c = [v if k in support else acb(0) for k, v in enumerate(c, band.lo)]
        return _moments(c, x, band, work)
    beta = band.scale.denominator
    exp = beta*(band.index+1)
    jet = [acb(0)]*(degree(band, work)+1)
    for k in range(band.lo, band.hi+1):
        if support is None or k in support:
            jet[k-band.lo] = q[k]*_two(exp*(k-band.peak)-y[band.peak])
    return [jet]


def _critical(p, b):
    """Return W*conjugate(W) with exact integer coefficients."""
    x, y, u, v = p.x, p.y, b.x, b.y

    def det(a, b):
        return a.derivative()*b-a*b.derivative()

    real, imag = det(x, u)-det(y, v), det(x, v)+det(y, u)
    return real*real+imag*imag


def _exclude(p, b, grid, stats):
    v = _critical(p, b)
    if v.degree() < 0 or not (v[0] % 2):
        raise ArithmeticError("singular local map")
    P, B = p.poly(), b.poly()
    images = [-P[0]/B[0], -P[B.degree()]/B[B.degree()]]
    for value in images:
        grid.exclude(value)
    stats.images += 2
    # Near common factors the rational image can lose precision.
    # Only use ball values if they prove a safe exclusion or dismissal.
    for prec in (grid.step.distance+80, ctx.prec, ctx.prec*2, ctx.prec*4):
        with ctx.workprec(prec):
            points = _isolate(v)
            try:
                for z in points:
                    den = B(z)
                    if den.contains(0):
                        raise ArithmeticError("unresolved denominator")
                    grid.exclude(-P(z)/den)
                stats.images += len(points)
                return
            except ArithmeticError:
                continue
    raise ArithmeticError("critical value precision budget exhausted")


def _choose(q, group, bands, y, work, step, stats, active):
    grid = _Grid(step, intervals=False)
    support = set(group)
    for band in bands:
        if band.scale > 1 and band not in active:
            continue
        jets = _jets(q, y, band, work)
        directions = _jets(q, y, band, work, support)
        for k, (a, b) in enumerate(zip(jets, directions)):
            if band.scale > 1 and k not in active[band]:
                continue
            _exclude(_round(a, work, "P"), _round(b, work, "B"), grid, stats)
    index, t = grid.choose()
    stats.rounds += 1
    stats.blocked += len(grid.blocked)
    stats.selected.append((index, -step.distance))
    for k in group:
        q[k] *= 1+t
        if not q[k].is_exact():
            raise ArithmeticError("inexact perturbation")


def _count(q, bands, y, work, stats, scout):
    h = _two(-work.m)
    centers = _Centers(work.m-2*work.span)
    allowance = _two(-work.accuracy)+_two(work.curvature-2*work.m)
    for b in bands:
        if b.scale > 1:
            continue
        for jet in _jets(q, y, b, work):
            model = _round(jet, work)
            Q = model.poly()
            derivative = Q.derivative()
            beta = b.scale.denominator
            for ball in _isolate(model.norm()):
                v = ball.mid()
                if not (v.abs_lower() >= _two(-2*beta)+h and v.abs_upper()+h <= 1):
                    continue
                if not Q(v).abs_upper()+allowance < h*derivative(v).abs_lower():
                    continue
                z = v*_two(beta*(b.index+1))
                center = z.mid()
                if not (z-center).abs_upper() <= h*center.abs_lower()/4:
                    continue
                if centers.insert(center):
                    stats.accepted += 1
                else:
                    stats.duplicates += 1
    # Wide windows use the same counted search as the annular solver.
    # Both coordinates insert into a common grid at the larger radius.
    if len(centers.roots) == len(q)-1:
        return centers.roots
    wide = [b for b in bands if b.scale > 1]
    for guess in ((True, False) if scout else (False,)):
        for center in _propose(q, y, wide, work, stats, guess):
            if centers.insert(center):
                stats.accepted += 1
                if len(centers.roots) == len(q)-1:
                    return centers.roots
            else:
                stats.duplicates += 1
    raise ArithmeticError("incomplete list of counted disks")


def solve_local(a, *, bits=34, span=None, scout=True):
    """Exercise the deterministic reduction, with no C solver or preset.

    Use small problems. Actual isolation of the integer polynomials is
    expensive, particularly in wide windows. A finite check may fail.
    """
    a = list(map(complex, a))
    if not a or not a[-1] or any(not math.isfinite(x) for z in a for x in (z.real, z.imag)):
        raise ValueError("expected finite coefficients with a nonzero leading term")
    offset = next(k for k, z in enumerate(a) if z)
    a = a[offset:]
    n = len(a)-1
    work, steps = plan(max(1, n), bits, span)
    stats = LocalStats(trials=1)
    zeros = [acb(0)]*offset
    if n == 0:
        return AnnularRoots(zeros, zeros+[acb(a[0])], arb(0), arb(0), arb(0), stats)
    y = heights(a)
    bands = cover(y, work.height, work.span, fractional=True)
    stats.bands = len(bands)
    stats.charts = sum(1 if b.scale <= 1 else 4*b.scale for b in bands)
    stats.total_degree = sum(degree(b, work) for b in bands)
    if 20*stats.total_degree >= 1 << (steps[0].grid-1):
        raise ArithmeticError("insufficient grid")
    with ctx.workprec(work.precision):
        q = [acb(z) for z in a]
        groups = grouped_support(a, "two")
        wide = [b for b in bands if b.scale > 1]
        active = dict(_screen(a, y, wide, groups, bits, work, stats)) if wide else {}
        for group, step in zip(groups, steps):
            _choose(q, group, bands, y, work, step, stats, active)
        roots = _count(q, bands, y, work, stats, scout)
        delta, eta = _two(3+2*work.span-work.m), _two(-bits-2)
        bound = ((1+eta)*(1+n*delta)**n-1).upper()
        if not bound <= _two(-bits):
            raise ArithmeticError("insufficient output accuracy")
        return AnnularRoots(zeros+roots, zeros+q, bound, bound, delta, stats)
