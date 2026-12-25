"""Deterministic guarded root solving by local derivative exclusions.

The usual first attempt uses fixed dyadics and disjoint counted disks.
Use preset=False to force the two-stage selection by subdivision.

"""
from dataclasses import dataclass, field
from flint import acb, acb_poly, arb, arb_poly, ctx
import math

from annular import (AnnularRoots, Statistics, _model, _model_budget, _moments,
                     _search, _two, _window, budget)
from chart_cover import cover, heights
from perturbation import grouped_support


@dataclass
class Selection(Statistics):
    rounds: int = 0
    active: int = 0
    bins: int = 0
    patches: int = 0
    images: int = 0
    blocked: int = 0
    splits: int = 0
    deepest: int = 0
    selected: list = field(default_factory=list)


@dataclass(frozen=True)
class Step:
    exponent: int
    grid: int
    signal: int
    curvature: int

    @property
    def distance(self):
        return self.exponent + self.grid

    @property
    def depth(self):
        return self.distance + self.signal + self.curvature + 6

    @property
    def accuracy(self):
        return self.distance + 2*self.signal + self.curvature + 19


def plan(n, bits, span, colors):
    """One grid index per group. No loop over all the grid points."""
    if colors not in (1, 2):
        raise ValueError("expected one or two colors")
    t = n.bit_length()
    c = budget(n, bits, span, "two").curvature
    signal = t+11
    grid = t+16
    while True:
        steps = [Step(bits+2+i*(grid+2*signal+2*c+15), grid, signal, c) for i in range(colors)]
        j = steps[-1].distance+signal+9
        m = j+c+2*t+16
        work = _model_budget(t, span, m, m+j+18, c)
        # Per chart, fewer than 2^14 D^3 cells at any one depth.
        charts = 192*(work.height+span)*n
        max_blocked = 5*charts*(1 << 14)*work.degree**3*(steps[-1].depth+1)
        if max_blocked < (1 << (grid-2)):
            return work, steps
        grid = max_blocked.bit_length()+2


class _Grid:
    def __init__(self, step, intervals=True):
        self.step = step
        self.intervals = intervals
        self.blocked = set()
        self.bins = set()
        self.width = 1 << (step.grid-7)
        self.low = (1 << (step.grid-1))+1
        self.high = (1 << step.grid)+1

    def exclude(self, value):
        """Reserve a full grid step around the image, including ball errors."""
        x = value.real * _two(self.step.distance)
        if (x < self.low-1 or x > self.high or
                abs(value.imag) > _two(-self.step.distance)):
            return
        if not x.is_finite():
            raise ArithmeticError("unbounded local image")
        i = int(x.mid().floor().unique_fmpz())
        if not abs(x-i) <= 2:
            raise ArithmeticError("indeterminate local exclusion")
        self.blocked.update(range(max(i-2, self.low), min(i+3, self.high)))

    def reserve(self, value):
        """Optional broad exclusions, costing at most 1/4 of the grid."""
        x = value.real*_two(self.step.distance)
        if (x < self.low-1 or x > self.high or
                abs(value.imag) > _two(-self.step.distance)):
            return True
        if not x.is_finite():
            return False
        # The whole image is enclosed. Include one extra grid step at
        # either end for the discrepancy between a model and a true root.
        a = max(self.low, int((x-1).lower().floor().unique_fmpz()))
        b = min(self.high-1, int((x+1).upper().ceil().unique_fmpz()))
        bins = set(range((a-self.low)//self.width, (b-self.low)//self.width+1))
        if len(self.bins | bins) > 16:
            return False
        self.bins.update(bins)
        return True

    def choose(self):
        i = self.high-1
        while i >= self.low:
            j = (i-self.low)//self.width
            if j in self.bins:
                i = self.low+j*self.width-1
            elif i in self.blocked:
                i -= 1
            else:
                return i, arb((i, -self.step.distance))
        raise ArithmeticError("no free perturbation in grid")


def _children(i, j, depth):
    # Retain the same target rectangle as in the root-counting proof.
    for x in (2*i-1, 2*i+1):
        if 64*(abs(x)-1) <= 23 << depth:
            for y in (2*j-1, 2*j+1):
                if 64*(abs(y)-1) <= 51 << depth:
                    yield x, y


def _exact_frontier(p, d, live, depth, grid, stats):
    """Enforce the frontier bound by exact polynomial variation tests."""
    from annular import _coordinate, _shift_exact

    degree = max(p.degree(), d.degree())
    exponent = min(int(v.man_exp()[1]) for poly in (p, d) for a in poly
                   for v in (a.real, a.imag) if not v.is_zero())

    def convert(poly):
        return [(_coordinate(poly[k].real, exponent), _coordinate(poly[k].imag, exponent))
                for k in range(degree+1)]

    def stable(f):
        return max(map(abs, f[0])) >= 2*sum(abs(u)+abs(v) for u, v in f[1:])

    def critical(f, g):
        result = [(0, 0)]*(2*degree)
        for k, (x, y) in enumerate(f):
            for j, (u, v) in enumerate(g):
                if k == j:
                    continue
                a, b = result[k+j-1]
                result[k+j-1] = a+(k-j)*(x*u-y*v), b+(k-j)*(x*v+y*u)
        return result

    a, b = convert(p), convert(d)
    keep = []
    for i, j in live:
        v = _shift_exact(b, i, j, depth)
        if not stable(v):
            keep.append((i, j))
            continue
        u = _shift_exact(a, i, j, depth)
        if degree and not stable(critical(u, v)):
            keep.append((i, j))
            continue
        stats.images += 1
        grid.exclude(-acb(*u[0])/acb(*v[0]))
    return keep


_FIRST_DEPTH = 3


def _box(x, y, half):
    return acb(arb(x*half, half), arb(y*half, half))


def _screen(a, y, bands, groups, bits, work, stats):
    """Keep only cells where some permitted perturbation can be singular."""
    t = (len(a)-1).bit_length()
    small = _model_budget(t, work.span, 0, 36, work.curvature)
    changing = {j for group in groups for j in group}
    active = []
    with ctx.workprec(small.precision):
        original = list(map(acb, a))
        eta = _two(-bits-2)
        slack = _two(-small.accuracy)
        for band in bands:
            c, x = _window(original, y, band)
            mass = other = derivative = arb(0)
            total = best = arb(0)
            for k, (v, freq) in enumerate(zip(c, x), band.lo):
                if v.is_zero():
                    continue
                growth = _two(1)**(abs(freq)/2)
                b = v.abs_upper()*growth
                term = abs(freq)*b
                total += term
                candidate = (1-eta)*abs(freq)*v.abs_lower()/growth+(1+eta)*term
                if candidate > best:
                    best = candidate
                if k != band.peak:
                    other += b
                if k in changing:
                    mass += b
                    derivative += b*abs(freq)
            peak = c[band.peak-band.lo].abs_lower()
            if (1-eta)*peak > (1+eta)*other+slack:
                continue
            # One dominant term of G' suffices for every angle.
            if best > (1+eta)*total+slack+_two(-bits-12):
                continue
            bound = eta*mass + slack
            slope = eta*derivative + slack + _two(-bits-12)
            charts = {}
            for k, jet in enumerate(_moments(c, x, band, small)):
                p = acb_poly(jet)
                dp = p.derivative()
                major = None
                live = [(0, 0)]
                for depth in range(_FIRST_DEPTH+1):
                    if not live:
                        break
                    half = _two(-depth)
                    keep = []
                    for i, j in live:
                        w = _box(i, j, half)
                        if p(w).abs_lower() > bound or dp(w).abs_lower() > slope:
                            continue
                        if depth == _FIRST_DEPTH:
                            if major is None:
                                major = _Bounds(p, order=8)
                            center, r = acb(i*half, j*half), half*arb(1.415)
                            a0, a1, da, db = major.variation(center, center.abs_upper()+r, r)
                            if a0.abs_lower() > bound+da or a1.abs_lower() > slope+db:
                                continue
                            keep.append((i, j))
                        else:
                            keep.extend(_children(i, j, depth+1))
                    live = keep
                if live:
                    charts[k] = live
            if charts:
                stats.active += len(charts)
                active.append((band, charts))
    return active


class _Bounds:
    """Taylor terms through order m-1 with an absolute tail majorant."""
    def __init__(self, f, order=8):
        self.m = max(2, min(order, f.degree()+1))
        self.jet = [f]
        for k in range(1, self.m):
            self.jet.append(self.jet[-1].derivative()*(arb(1)/k))
        self.last = arb_poly([math.comb(k, self.m)*x.abs_upper()
                              for k, x in enumerate(f.coeffs()) if k >= self.m])

    def variation(self, center, edge, radius):
        tail = self.last(edge)
        der = self.m*tail
        for k in range(self.m-1, 1, -1):
            v = self.jet[k](center).abs_upper()
            tail = v+radius*tail
            der = k*v+radius*der
        a, b = self.jet[0](center), self.jet[1](center)
        return a, b, radius*(b.abs_upper()+radius*tail), radius*der

    def at(self, center, edge, radius):
        a, b, ea, eb = self.variation(center, edge, radius)
        pad = arb(0, ea)
        dpad = arb(0, eb)
        return a+acb(pad, pad), b+acb(dpad, dpad), a


def _local_exclusions(p, d, grid, stats, cells=None):
    """Find bad real parameters for one pair of exact dyadic models."""
    if d.degree() < 0:
        return
    step = grid.step
    tau = _two(-step.exponent)
    signal = _two(-step.signal)
    defect = _two(8-step.accuracy)
    slope = _two(-step.distance-step.signal-8)
    P, D = _Bounds(p, order=10), _Bounds(d, order=4)
    limit = (1 << 14)*max(1, p.degree(), d.degree())**3
    start = _FIRST_DEPTH if cells is not None else 0
    if cells is None:
        cells = [(0, 0)]
    for depth in range(start, step.depth+1):
        if not cells:
            break
        stats.deepest = max(stats.deepest, depth)
        stats.patches += len(cells)
        half = _two(-depth)
        radius = half*arb(1.415)
        live = []
        for i, j in cells:
            z = acb(i*half, j*half)
            edge = z.abs_upper()+radius
            u, v, uc = D.at(z, edge, radius)
            top = u.abs_upper()
            if top < 2*signal:
                continue
            a, b, ac = P.at(z, edge, radius)
            low = u.abs_lower()
            if a.abs_lower() > tau*top+defect or a.abs_upper()+defect < (tau/2)*low:
                continue
            if b.abs_lower() > tau*v.abs_upper()+slope+defect:
                continue
            image = depth == step.depth
            # For the small-derivative shortcut alone, B could vary
            # widely inside the cell. Also require a reliable center.
            if not image and low >= signal/2:
                w = b*u-a*v
                # Z = (P+tD)'D-(P+tD)D' is independent of t.
                if w.abs_lower() > (slope+defect)*top+v.abs_upper()*defect:
                    continue
                if grid.intervals and grid.reserve(-a/u):
                    continue
                image = (top <= 3*low and w.abs_upper() <= 3*w.abs_lower() or
                         4*half*w.abs_upper() <= _two(-step.distance)*low**2)
            if image:
                if uc.abs_upper() < signal/2:
                    continue
                if not uc.abs_lower() > 0:
                    raise ArithmeticError("unable to enclose central denominator")
                stats.images += 1
                grid.exclude(-ac/uc)
            else:
                live.append((i, j))
        if 4*len(live) > limit:
            live = _exact_frontier(p, d, live, depth, grid, stats)
            if 4*len(live) > limit:
                raise ArithmeticError("exclusion frontier too wide")
        stats.splits += len(live)
        cells = [z for i, j in live for z in _children(i, j, depth+1)]


def _choose(q, y, active, group, work, step, stats, intervals):
    """One real choice for this group simultaneously in all charts."""
    n = len(q)-1
    local = _model_budget(n.bit_length(), work.span, work.m, step.accuracy, work.curvature)
    grid = _Grid(step, intervals)
    selected = set(group)
    with ctx.workprec(local.precision):
        for band, charts in active:
            if not any(j in selected for j in range(band.lo, band.hi+1)):
                continue
            c, x = _window(q, y, band)
            terms = [v if j in selected else acb(0) for j, v in enumerate(c, band.lo)]
            jets = _moments(c, x, band, local)
            directions = _moments(terms, x, band, local)
            for k, cells in charts.items():
                _local_exclusions(_model(jets[k], local), _model(directions[k], local),
                                  grid, stats, cells)
    stats.bins += len(grid.bins)
    i, t = grid.choose()
    stats.rounds += 1
    stats.blocked += len(grid.blocked)
    stats.selected.append((i, -step.distance))
    for j in group:
        q[j] *= 1+t
        if not q[j].is_exact():
            raise ArithmeticError("inexact perturbation")


def solve_deterministic(a, *, bits=34, span=8, preset=True, scout=True, intervals=True):
    """Return checked dyadic centers, with no random perturbations.

    A fixed preliminary polynomial is optional. If it fails, cover
    all possible root locations and select the perturbations by local
    exclusion. Set intervals=False to use only point exclusions. Only
    disjoint, counted disks contribute to the result.
    """
    a = list(map(complex, a))
    if not a or not a[-1] or any(not math.isfinite(x) for z in a for x in (z.real, z.imag)):
        raise ValueError("expected finite coefficients with a nonzero leading term")
    offset = next(i for i, x in enumerate(a) if x)
    a = a[offset:]
    n = len(a)-1
    early = budget(max(1, n), bits, span, "two")
    stats = Selection()
    zeros = [acb(0)]*offset
    if not n:
        with ctx.workprec(early.precision):
            return AnnularRoots(zeros, zeros+[acb(a[0])], arb(0), arb(0), arb(0), stats)

    y = heights(a)
    groups = grouped_support(a, "two")
    for trial in ((True, False) if preset else (False,)):
        if trial:
            work = early
        else:
            work, steps = plan(n, bits, span, len(groups))
        bands = cover(y, work.height, span)
        stats.trials += 1
        stats.bands += len(bands)
        stats.charts += sum(4*r.scale for r in bands)
        with ctx.workprec(work.precision):
            q = [acb(z) for z in a]
            eta = _two(-bits-2)
            if trial:
                for group, shift in zip(groups, (-eta, eta/2)):
                    for j in group:
                        q[j] *= 1+shift
                if not all(z.is_exact() for z in q):
                    raise ArithmeticError("inexact preset")
            else:
                active = _screen(a, y, bands, groups, bits, work, stats)
                for group, step in zip(groups, steps):
                    _choose(q, y, active, group, work, step, stats, intervals)
            try:
                roots = _search(q, y, bands, work, stats, scout)
            except ArithmeticError:
                if trial:
                    continue
                raise
            if roots is None:
                continue
            delta = _two(3-work.m)
            bound = ((1+eta)*(1+n*delta)**n-1).upper()
            if not bound <= _two(-bits):
                raise ArithmeticError("insufficient output accuracy")
            return AnnularRoots(zeros+roots, zeros+q, bound, bound, delta, stats)
    raise ArithmeticError("deterministic subdivision did not certify a complete list")
