"""Deterministic selection and disk counting with explicit work limits.

 There is no polynomial root oracle, unbounded
precision loop or search through a complete parameter grid here. All tests
use enclosures. A workspace or precision failure never accepts a list.
"""
from dataclasses import dataclass

from flint import acb, acb_poly, arb, ctx

from annular import _Centers, _Chart, _two
from chart_cover import cover, heights
from local_bits import LocalStats, _jets, _round, degree, plan
from regularize import _Bounds, _Grid


@dataclass
class SearchStats(LocalStats):
    selector: str = ""
    shifts: int = 0
    max_width: int = 0
    grid_bits: int = 0
    limit: int = 0
    span: int = 0
    models_bits: int = 0
    narrow: int = 0
    wide: int = 0


class _Blocks(list):
    update = list.extend


class _SortedGrid(_Grid):
    """Sort once per round. No repeated scan over the unoccupied indices."""
    def __init__(self, step):
        super().__init__(step)
        self.blocked = _Blocks()

    def choose(self):
        self.blocked.sort()
        i, k = self.high-1, len(self.blocked)-1
        while i >= self.low:
            j = (i-self.low)//self.width
            if j in self.bins:
                i = self.low+j*self.width-1
                continue
            while k >= 0 and self.blocked[k] > i:
                k -= 1
            if k < 0 or self.blocked[k] != i:
                return i, arb((i, -self.step.distance))
            i -= 1
        raise ArithmeticError("no free grid point")


class _Mask:
    def __init__(self, length, group):
        self.bits = bytearray(length)
        for k in group:
            self.bits[k] = 1

    def __contains__(self, k):
        return self.bits[k]


def _cap(d, level, work):
    # The packing argument applies to B and W (degree <= 2d), or to Q.
    scale = 8*(work.accuracy+work.curvature+d+32)
    return (1 << 23)*d*(1+d.bit_length())*min(d, 1+scale//(level+1))


def _shift(f, center, radius):
    """Enclose f(center + radius*x) with a bounded-length convolution.

    Use direct composition only for constant degree. The DFT length is
    a power of two. Reversing the second DFT implements the inverse.
    """
    d = f.degree()
    if d < 1:
        return [f[0]]
    if d <= 32:
        return f(acb_poly([center, radius])).coeffs()
    length = 1 << (2*d).bit_length()
    with ctx.workprec(ctx.prec + 4*d*(d.bit_length()+4)):
        a, b = [acb(0)]*length, [acb(0)]*length
        b[0] = acb(1)
        fact = 1
        for i in range(d+1):
            if i:
                b[i] = (b[i-1]*center)/i
                fact *= i
            a[d-i] = f[i]*fact
        h = acb.dft([x*y for x, y in zip(acb.dft(a), acb.dft(b))])
        scale = arb(1)/length
        out = []
        for i in range(d+1):
            if i:
                scale = scale*radius/i
            out.append(h[i-d]*scale)
        return out


def _range(f, v, r, stats):
    """Center, lower and upper bound, and derivative upper bound."""
    stats.shifts += 1
    c = _shift(f, v, r)
    tail = arb(0)
    slope = arb(0)
    for k, a in enumerate(c[1:], 1):
        b = a.abs_upper()
        tail += b
        slope += k*b
    return (c[0], (c[0].abs_lower()-tail).lower(),
            (c[0].abs_upper()+tail).upper(), (slope/r).upper())


def _point(i, j, half):
    return acb(i*half, j*half)


def _children(cells):
    return [(2*x+i, 2*y+j) for x, y in cells for i in (-1, 1) for j in (-1, 1)]


def _frontier(live, d, level, work, stats):
    stats.max_width = max(stats.max_width, len(live))
    if len(live) > _cap(d, level, work):
        raise ArithmeticError("chart exceeded the proved packing budget")
    return _children(live)


def _exclude_cell(p, b, v, radius, grid, stats, strong=False):
    step = grid.step
    signal = _two(-step.signal)
    r = _two(-step.distance)
    if strong:
        # Exact dyadic models, with sufficient precision to form the
        # coefficients of the Wronskian, including cancellation.
        u, low, top, _ = _range(b, v, radius, stats)
        if top < 2*signal:
            return True
        if not (low > 0 and top <= 3*low):
            return False
        _, wl, wh, _ = _range(p[1], v, radius, stats)
        if not (wh <= 3*wl or 2*radius*wh <= r*low**2):
            return False
        grid.exclude(-p[0](v)/u)
        stats.images += 1
        return True

    edge = v.abs_upper()+radius
    u, db, uc = b.at(v, edge, radius)
    top = u.abs_upper()
    if top < 2*signal:
        return True
    a, dp, ac = p.at(v, edge, radius)
    low = u.abs_lower()
    eta = _two(-step.exponent)
    defect = _two(8-step.accuracy)
    slope = r*signal/256
    if (a.abs_lower() > eta*top+defect or a.abs_upper()+defect < (eta/2)*low
            or dp.abs_lower() > eta*db.abs_upper()+slope+defect):
        return True
    if low >= signal/2:
        w = dp*u-a*db
        if w.abs_lower() > (slope+defect)*top+db.abs_upper()*defect:
            return True
        if grid.reserve(-a/u):
            return True
        if (top <= 3*low and w.abs_upper() <= 3*w.abs_lower()
                or 2*radius*w.abs_upper() <= r*low**2):
            grid.exclude(-ac/uc)
            stats.images += 1
            return True
    return False


def _domain(band, work):
    # Allow h/16 around a covered point for the nearby model zero.
    guard = _two(-work.m-4)
    if band.scale > 1:
        return arb(0), arb(7)/8
    beta = band.scale.denominator
    return (_two(-3*beta).sqrt()-guard).lower(), (_two(-beta).sqrt()+guard).upper()


def _exclude(P, B, grid, work, stats, domain):
    if B.degree() < 0:
        return
    step = grid.step
    d = max(1, P.degree(), B.degree())
    p, b = _Bounds(P), _Bounds(B, order=4)
    W = None
    cells = [(0, 0)]
    for depth in range(step.depth+1):
        if not cells:
            return
        stats.deepest = max(stats.deepest, depth)
        stats.patches += len(cells)
        half = _two(-depth)
        radius = 2*half
        inner, edge = domain[0]-radius, domain[1]+radius
        live = []
        for i, j in cells:
            v = _point(i, j, half)
            if v.abs_lower() > edge or v.abs_upper() < inner:
                continue
            if depth == step.depth:
                u = B(v)
                if u.abs_upper() < _two(-step.signal-1):
                    continue
                if u.contains(0):
                    raise ArithmeticError("unresolved terminal denominator")
                grid.exclude(-P(v)/u)
                stats.images += 1
            elif not _exclude_cell(p, b, v, radius, grid, stats):
                live.append((i, j))
        if len(live) > 8*d:
            if W is None:
                with ctx.workprec(2*work.precision+4*d+64):
                    W = P.derivative()*B-P*B.derivative()
            live = [(i, j) for i, j in live if not _exclude_cell(
                (P, W), B, _point(i, j, half), radius, grid, stats, True)]
        stats.splits += len(live)
        cells = _frontier(live, d, depth, work, stats)


def _select(q, y, bands, groups, steps, work, stats):
    for group, step in zip(groups, steps):
        grid = _SortedGrid(step)
        support = _Mask(len(q), group)
        for band in bands:
            if not any(i in support for i in range(band.lo, band.hi+1)):
                continue
            pp = _jets(q, y, band, work)
            bb = _jets(q, y, band, work, support)
            domain = _domain(band, work)
            for p, b in zip(pp, bb, strict=True):
                _exclude(_round(p, work).poly(), _round(b, work).poly(), grid, work, stats,
                         domain)
        index, t = grid.choose()
        stats.rounds += 1
        stats.selected.append((index, -step.distance))
        stats.blocked += len(grid.blocked)
        stats.bins += len(grid.bins)
        for k in group:
            q[k] *= 1+t
            if not q[k].is_exact():
                raise ArithmeticError("inexact group multiplier")


class _Narrow(_Chart):
    """Same refinement, but in the monomial coordinate rather than log z."""
    def __init__(self, model, band, work, stats):
        self.work, self.stats = work, stats
        self.band = band
        self.model, self.derivative = model, model.derivative()
        beta = band.scale.denominator
        self.factor = _two(beta*(band.index+1))
        self.h = _two(-work.m)
        self.lower = _two(-2*beta)+self.h
        self.allowance = _two(-work.accuracy)+_two(work.curvature-2*work.m)

    def certificate(self, v, data=None):
        if not (v.abs_lower() >= self.lower and v.abs_upper()+self.h <= 1):
            return None
        a, b = self.pair(v) if data is None else data
        if not a.abs_upper()+self.allowance < self.h*b.abs_lower():
            return None
        z = v*self.factor
        if (z-z.mid()).abs_upper() <= self.h*z.mid().abs_lower()/4:
            return z.mid()
        return None


def _count_chart(chart, cutoff):
    Q, work, stats = chart.model, chart.work, chart.stats
    d = Q.degree()
    if d < 1:
        return
    bounds = _Bounds(Q)
    domain = _domain(chart.band, work)
    cells = [(0, 0)]
    for depth in range(work.m+8):
        if not cells:
            return
        stats.deep = max(stats.deep, depth)
        stats.cells += len(cells)
        half = _two(-depth)
        radius = 2*half
        inner, edge = domain[0]-radius, domain[1]+radius
        live = []
        for i, j in cells:
            v = _point(i, j, half)
            length = v.abs_upper()
            if v.abs_lower() > edge or length < inner:
                continue
            if depth == work.m+7:
                center = chart.certificate(v)
                if center is not None:
                    yield center
                continue
            a, b, da, db = bounds.variation(v, length+radius, radius)
            if a.abs_lower() > da or b.abs_upper()+db < cutoff:
                continue
            if radius*b.abs_lower() > a.abs_upper()+radius*db:
                result = chart.refine(v)
                if result is not None and (result[0]-v).abs_upper()+chart.h < radius:
                    yield result[1]
                    continue
            live.append((i, j))
        if len(live) > 8*d:
            keep = []
            for i, j in live:
                _, low, _, slope = _range(Q, _point(i, j, half), radius, stats)
                if not (low > 0 or slope < cutoff):
                    keep.append((i, j))
            live = keep
        cells = _frontier(live, d, depth, work, stats)


def _count(q, y, bands, work, stats, cutoff):
    centers = _Centers(work.m-2*work.span)
    for band in bands:
        for k, jet in enumerate(_jets(q, y, band, work)):
            Q = _round(jet, work).poly()
            stats.models += 1
            chart = (_Narrow(Q, band, work, stats) if band.scale <= 1
                     else _Chart(Q, band, k, work, stats))
            for z in _count_chart(chart, cutoff):
                if centers.insert(z):
                    stats.accepted += 1
                    if len(centers.roots) == len(q)-1:
                        return centers.roots
                else:
                    stats.duplicates += 1
    raise ArithmeticError("finite search did not count a complete list")


def search(a, bits, groups, stats, span=None):
    """Full general deterministic reduction. No guess or root finder."""
    stats.selector = "charts"
    n = len(a)-1
    t = n.bit_length()
    if span is None:
        # Keep s proportional to lambda, with a smaller practical constant.
        span = 1 << ((128+bits+t-1).bit_length()-4)
    grid = t+40+8*(128+bits+t+span).bit_length()
    work, steps = plan(n, bits, span, grid_bits=grid)
    y = heights(a)
    bands = cover(y, work.height, span, fractional=True)
    stats.trials += 1
    stats.bands += len(bands)
    stats.charts += sum(1 if b.scale <= 1 else 4*b.scale for b in bands)
    stats.narrow = sum(b.scale <= 1 for b in bands)
    stats.wide = len(bands)-stats.narrow
    stats.total_degree = sum(degree(b, work) for b in bands)
    stats.span, stats.grid_bits = span, grid
    stats.models_bits = work.precision
    stats.limit = max(steps[-1].depth, work.m+7)
    # Prove enough point slots before any grid selection. Another quarter
    # of the grid is available for the optional whole-interval exclusions.
    D = max(work.degree, span+1)
    possible = stats.charts+4*stats.total_degree*(_cap(D, 0, work)//D)*steps[-1].depth
    if 5*possible >= 1 << (grid-2):
        raise ArithmeticError("insufficient grid for the frontier budget")
    with ctx.workprec(work.precision):
        q = list(map(acb, a))
        _select(q, y, bands, groups, steps, work, stats)
        j = steps[1].distance+steps[1].signal+9
        roots = _count(q, y, bands, work, stats, _two(-j-2))
        return roots, 3+2*span-work.m, work.precision


# F_65537 contains both square roots +/-256 of -1. A successful reduction
# certifies simplicity in characteristic zero, independently of the solver.
_PRIME = 65537


def _residue(x):
    a, b = float(x).as_integer_ratio()
    return (a*pow(b, -1, _PRIME)) % _PRIME


def _modular_choice(a, bits, stats):
    """Pick a dyadic change of the constant term using exact modular gcds."""
    from flint import nmod_poly
    n = len(a)-1
    if n > min(4096, 16*(bits+128+n.bit_length())):
        return None
    g = n.bit_length()+36
    unit = pow(2, -(bits+2+g), _PRIME)
    parts = [(_residue(x.real), _residue(x.imag)) for x in a]
    for imag in (256, -256):
        terms = [(x+imag*y) % _PRIME for x, y in parts]
        if not (terms[0] and terms[n]):
            continue
        c = terms[0]
        stats.rounds += 1
        stats.grid_bits = g
        for j in range(n):
            index = (1 << g)-j
            terms[0] = c*(1+index*unit) % _PRIME
            p = nmod_poly(terms, _PRIME)
            if p.gcd(p.derivative()).degree() == 0:
                stats.selected.append((index, -bits-2-g))
                q = list(map(acb, a))
                q[0] *= 1+arb((index, -bits-2-g))
                if not q[0].is_exact():
                    raise ArithmeticError("inexact scalar perturbation")
                return q
            stats.blocked += 1
        raise ArithmeticError("modular selection exceeded its degree bound")
    return None


def _guesses(q):
    """Speculation only. The degree cap also bounds the companion solve."""
    if len(q) == 2:
        return [(-q[0]/q[1]).mid()]
    if len(q) == 3:
        # Form the larger numerator first. Obtain the other root from the
        # product, avoiding cancellation across arbitrarily wide scales.
        a, b, c = q[2], q[1], q[0]
        disc = (b*b-4*a*c).mid().sqrt()
        u = max((-b+disc, -b-disc), key=lambda z: z.abs_lower())
        if u.contains(0):
            return []
        return [(u/(2*a)).mid(), (2*c/u).mid()]
    import numpy as np
    with np.errstate(all="ignore"):
        values = np.array([complex(z) for z in reversed(q)])
        if not np.all(np.isfinite(values)) or not values[0]:
            return []
        # Skip extreme companion ratios before entering LAPACK.
        if not np.all(np.isfinite(values/values[0])):
            return []
        try:
            return [acb(complex(z)) for z in np.roots(values)]
        except (np.linalg.LinAlgError, ValueError, FloatingPointError):
            return []


def _newton_disks(q, bits, *, translate=False):
    """Certify n disjoint disks by |p'/p| <= n/dist(z, roots)."""
    n = len(q)-1
    m = bits+2*n.bit_length()+8
    h = _two(-m)
    centers = _Centers(m)
    p = acb_poly(q)
    dp = p.derivative()
    if translate:
        # Move a tight common cluster to the origin before producing
        # guesses. Neither the shift nor the translated coefficients are
        # trusted. Both Newton and the disk test still evaluate p itself.
        center = (-q[-2]/(n*q[-1])).mid()
        shifted = p(acb_poly([center, 1]))
        seeds = [(z+center).mid() for z in _guesses([v.mid() for v in shifted])]
    else:
        seeds = _guesses(q)
    for z in seeds:
        for _ in range(8+m.bit_length()):
            if not z.is_finite() or z.is_zero():
                return None
            a, b = p(z), dp(z)
            if b.contains(0):
                return None
            if n*a.abs_upper() < h*z.abs_lower()*b.abs_lower():
                if not centers.insert(z):
                    return None
                break
            z = (z-a/b).mid()
        else:
            return None
    if len(centers.roots) == n:
        return centers.roots, 3-m
    return None
