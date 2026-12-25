"""Deterministic integer recovery for binary64 polynomials.

The only outside numerical primitives are exact integer arithmetic.
FLINT balls are used as output containers, not for the search. All
coefficients, centers and thresholds in the search are fixed-grid pairs.

"""
from __future__ import annotations

from dataclasses import dataclass, field, replace
import math

from dyadic_arithmetic import (
    ZERO, Point, excludes, mul, norm, peak, product, quotient, rescale,
    times, translate, weight,
)
from ordered_keys import OrderedKeys


@dataclass(slots=True, frozen=True)
class Budget:
    n: int
    target: int
    tau: int
    t: int
    span: int
    grid: int
    curvature: int
    radius: int
    degree: int
    steps: tuple[int, int]  # exponent of the parameter grid spacing
    slope: int
    relative: int
    m: int
    accuracy: int
    model: int
    precision: int
    depth: int
    last: int
    charts: int
    cells: int
    bitwise: bool = False


@dataclass(slots=True)
class RestartStats:
    budget: Budget | None = None
    selected: list[tuple[int, int]] = field(default_factory=list)
    models: int = 0
    checkpoints: int = 0
    long_moves: int = 0
    shortened: int = 0
    scouts: int = 0
    declined: int = 0
    blocked: int = 0
    cells: int = 0
    screened: int = 0
    half: int = 0
    delayed: int = 0
    deepest: int = 0
    pellet: int = 0
    graeffe: int = 0
    near: int = 0
    newton: int = 0
    terminal: int = 0
    duplicates: int = 0
    sweeps: int = 0
    disks: int = 0


@dataclass(slots=True)
class Restart:
    roots: list
    bound: float
    stats: RestartStats
    method: str = "integer"


def _integers(a):
    """Remove a single common power-of-two denominator, exactly."""
    pairs = [(x.real.as_integer_ratio(), x.imag.as_integer_ratio()) for x in a]
    den = max(max(r[1], i[1]) for r, i in pairs)
    return [(x * (den // d), y * (den // e)) for (x, d), (y, e) in pairs]


def plan(n, bits, tau, *, span=None):
    """Explicit budgets. A smaller span forces more rings for testing."""
    if n < 1 or not 1 <= bits <= 1074 or not 3 <= tau <= 2100:
        raise ValueError("invalid degree, precision or binary64 exponent range")
    t = n.bit_length()
    length = bits + tau + t + 16
    if span is None:
        span = length
    if not isinstance(span, int) or not 1 <= span <= length:
        raise ValueError("span must be a positive integer at most b+tau+T+16")
    a = tau + t + 2
    c = tau + 3*t + span + 6

    def budgets(loss):
        r0 = bits + 3 + g
        j0 = r0 + loss + 9
        r1 = j0 + tau + t + 6 + g
        j = r1 + loss + 9
        relative = j + c + 16
        m = relative + a + 8
        return (r0, r1), j, relative, m, m + j + 20

    # Determine the grid from the actual packing bound. The loop
    # increases g strictly and stops by T+32+5 bitlength(L).
    g = t + 1
    while True:
        c = tau + 3*t + span + 6
        base = budgets(0)[-1] + tau + t + 2*span + 16
        d = min(n, (12*base+10)//11)
        # Keep a single full model within the short kernel whenever
        # doing so still satisfies the linear-in-precision degree bound.
        if span == length and n <= min(1024, 29*length):
            d = n
        full = d == n and span == length
        if full:
            c -= span
        last = 0 if full else 1 << max(1, ((n-1)//span).bit_length())
        charts = 1 if full else 8*(3*last-2)
        steps, j, relative, m, accuracy = budgets((d+15)//16)
        if d < n and 7*d < 6*(accuracy+tau+t+2*span+12):
            raise ArithmeticError("insufficient Taylor degree")
        depth = steps[-1] + c + d.bit_length() + 12
        cells = 1 + (1 << 25)*d*max(depth, m+2)
        needed = 1 + (5*charts*cells).bit_length()
        if needed <= g:
            break
        if needed > t + 32 + 5*length.bit_length():
            raise ArithmeticError("parameter grid exhausted")
        g = needed

    model = accuracy + t + 18
    precision = model + (d+3)//4 + 16*max(d,depth,m+2).bit_length() + 64
    return Budget(n, bits, tau, t, span, g, c, a, d, steps, j, relative, m,
                  accuracy, model, precision, depth, last, charts, cells)


@dataclass(slots=True)
class Chart:
    poly: list[Point]     # fixed-grid model, denominator 2**work.model
    omega: Point          # unit direction on the same grid
    scale: int = 0        # zero for the full polynomial
    radial: int = 0       # coordinate z = omega*(radial/2 + u)/scale
    reflect: bool = False  # also emit the conjugate in the original plane


def _ratio(row, shifts, k, bits):
    """Round (a_k/a_0) times the exact chosen endpoint multiplier."""
    numer = row[k]
    if k == 0 or k == len(row)-1:
        index = 0 if k == 0 else 1
        b, exp = shifts[index]
        if b:
            x, y = numer
            factor = (1 << exp) + b
            return quotient((mul(x, factor), mul(y, factor)), row[0], bits-exp)
    return quotient(numer, row[0], bits)


def _ring(row, shifts, work, sigma, edge, *, native=True):
    """Compute all angular models for one ring, with a shared error bound."""
    from dyadic_rings import models
    for jet,omega,radial in models(row, shifts, work, sigma, edge, native=native):
        yield Chart(jet, omega, sigma, radial)


def _local_budget(chart, work, native):
    d = len(chart.poly)-1
    if d < 1 or d > work.degree:
        raise ArithmeticError("invalid local model length")
    local = work if d==work.degree else replace(work,degree=d)
    if native in ("words","words-exact","words-python") or (native is not None and d>1024):
        from dyadic_depth import traverse
        if native in ("words-exact","words-python"):
            from functools import partial
            return local,partial(traverse,native=native=="words-exact",screen=False)
        return local,traverse
    return local,None if native=="auto" else native


def _charts(row, shifts, work, native=True, *, boundary_first=False):
    if not work.last:
        yield Chart([_ratio(row, shifts, k, work.model) for k in range(work.n+1)],
                    (1 << work.model, 0))
        return
    reflect = all(not y for _,y in row)

    def ring(sigma, edge):
        values = _ring(row, shifts, work, sigma, edge, native=native)
        for j,chart in enumerate(values):
            if reflect and j > 4*sigma:
                break
            chart.reflect = reflect
            yield chart

    if boundary_first:
        yield from ring(work.last,True)
    sigma = 2
    while sigma <= work.last:
        yield from ring(sigma,False)
        sigma *= 2
    if not boundary_first:
        yield from ring(work.last,True)


def _initial(poly, work):
    """Taylor polynomial at 0, radius 4 in the first square."""
    return [rescale(z, work.precision-work.model+2*k) for k, z in enumerate(poly)]


def _length(level, work):
    # Bound discarded tail by one grid unit in total component norm.
    d = work.degree
    if level <= 2:
        return d+1
    return min(d+1, 1+(work.precision+work.curvature+2*d+4)//(level-2))


def _children(cell, work):
    level, i, j, v = cell
    count = _length(level+1, work)
    for sx, sy in ((-1,-1), (-1,1), (1,-1), (1,1)):
        yield level+1, 2*i+sx, 2*j+sy, translate(v, sx, sy, count)


def _uncertainty(level, work):
    return (level+1)*(2*work.degree+4)


def _empty(v, error, work, stats, scale=0):
    stats.graeffe += 1
    ok = excludes(v, error, work.degree, scale)
    if not ok:
        stats.near += 1
    return ok


def _visit(stats, level):
    stats.cells += 1
    stats.deepest = max(stats.deepest, level)


def _outside(i, j, level, chart, center_square=None):
    # Minimum distance of the square from zero. The angular cover
    # needs only |u| < 13/20. In a full chart include the unit circle.
    x, y = max(0, abs(i)-1), max(0, abs(j)-1)
    if center_square is None:
        r2 = mul(x, x)+mul(y, y)
    else:
        # Given i^2+j^2, obtain the nearest squared distance with
        # shifts and additions even for very deep cells.
        r2 = center_square - 2*(abs(i)+abs(j)) + bool(i) + bool(j)
    if chart.scale:
        # The nearest angular grid point satisfies these axis bounds.
        return (5*y > 2 << level or (50*x > 27 << level if i<0 else 2*x > 1 << level)
                or 400*r2 > 169 << (2*level))
    return r2 > 1 << (2*level)


def _half_weight(v):
    # A square fits inside |X| <= 1/2. Round the tail upward.
    return sum((norm(v[k]) >> k)+1 for k in range(1, len(v)))


def _exclusions(chart, step, work, stats, blocked, native=None):
    """Exclude parameters for one chart. The direction here is exactly 1."""
    stats.models += 1
    before = stats.cells
    r = 1 << (work.precision-step)
    g = 1 << work.grid
    hi, lo = r*g, r*(g//2)
    loss = (work.degree+15)//16
    threshold = r >> (loss+4)
    initial = _initial(chart.poly,work)

    def block(x):
        # Store distance from the top. Ignore positions outside the
        # candidate grid. No hashing or giant sparse bitset.
        top = g - ((-x) >> (work.precision-step))
        blocked.extend(j for j in range(top-2,top+3) if 0 <= j < g//2)
        return 1

    if native is not None:
        native(initial,chart,work,stats,step,False,lambda _,z: block(z[0]))
        return
    # Depth first. Ancestors on the active path remain available.
    ancestors = []
    todo = [(0,0,0,initial)]
    while todo:
        cell = todo.pop()
        level, i, j, v = cell
        _visit(stats, level)
        if _outside(i, j, level, chart):
            continue
        err = _uncertainty(level, work)
        x, y = v[0]
        radius = _half_weight(v) + err
        uncertainty = radius + (r >> 3)
        if abs(y) > uncertainty or x+lo > uncertainty or x+hi < -uncertainty:
            continue
        if radius <= r >> 2:
            block(x)
            continue
        derivative = [(k*a, k*b) for k, (a, b) in enumerate(v) if k]
        derr = work.degree*err
        if peak(derivative[0]) > _half_weight(derivative)+derr+threshold:
            stats.pellet += 1
            continue
        # A zero test on the ancestor five levels up sees a disk
        # of radius 32R. This avoids magnifying roundoff by 64^d.
        # The current translation error bounds the ancestor's too.
        if level >= 5:
            w = ancestors[level-5]
            outer = [(k*a,k*b) for k,(a,b) in enumerate(w) if k]
            if _empty(outer, derr, work, stats):
                continue
        if level == len(ancestors):
            ancestors.append(v)
        else:
            ancestors[level] = v
        if level >= work.depth:
            raise ArithmeticError("parameter subdivision exceeded its depth")
        todo.extend(_children(cell, work))
    if stats.cells-before > work.cells:
        raise ArithmeticError("parameter subdivision exceeded its packing bound")


def _choose(row, shifts, orientation, work, stats, native=None):
    step = work.steps[orientation]
    blocked = []
    native_rings = native is not None and not (work.bitwise and native=="words-python")
    for chart in _charts(row, shifts, work, native_rings):
        local, kernel = _local_budget(chart, work, native)
        _exclusions(chart, step, local, stats, blocked, kernel)
        # Keep the inexpensive list while it fits linear space. One
        # chart can emit at most 5*work.cells additional records.
        if isinstance(blocked, list) and len(blocked) > max(1024, work.n):
            from dyadic_exclusions import BlockedGrid
            length = work.target + work.tau + work.t + 16
            bitmap = BlockedGrid(5*work.charts*work.cells, length)
            bitmap.extend(blocked)
            blocked = bitmap
    # Among the first m+1 positions at least one survives m exclusions.
    if isinstance(blocked, list):
        stats.blocked += len(blocked)
        seen = bytearray(len(blocked)+1)
        for k in blocked:
            if k < len(seen):
                seen[k] = 1
        first = seen.index(0)
    else:
        stats.blocked += blocked.count
        first = blocked.first()
    index = (1 << work.grid) - first
    if not (1 << (work.grid-1)) < index <= 1 << work.grid:
        raise ArithmeticError("insufficient parameter choices")
    stats.selected.append((index, -step))
    return index, step


class _Distinct:
    """Disjointness in the original plane using exact dyadic coordinates."""

    def __init__(self, work):
        self.data = OrderedKeys()
        self.points = []
        self.relative = work.relative

    def add(self, z):
        x, y = z
        k = peak(z).bit_length()-1
        for e in (k, k-1, k+1):
            i, j = rescale(z, self.relative-e-6)
            if e == k:
                key = e, i, j
            for u in (i-1, i, i+1):
                for v in (j-1, j, j+1):
                    if (e, u, v) in self.data:
                        return False
        self.data.add(key)
        self.points.append(z)
        return True


def _inside(center, radius_shift, chart, work):
    """The whole disk lies in the proven uniform model domain."""
    p = work.precision
    r = 1 << (p+radius_shift)
    limit = 1 << p
    if chart.scale:
        limit = (2*limit)//3
    else:
        limit += 1 << (p-work.t-1)
    if r > limit:
        return False
    x, y = center
    return mul(x, x)+mul(y, y) <= mul(limit-r, limit-r)


def _original(center, chart, reverse, work):
    """Return a point in the original plane with denominator 2**(m+8)."""
    p = work.precision
    if chart.scale:
        x, y = center
        t = x + (chart.radial << (p-1)), y
        center = times(t, chart.omega, work.model + chart.scale.bit_length()-1)
    if peak(center) <= 1 << (p-work.radius-2):
        return None
    if reverse:
        return quotient((1 << p, 0), center, work.m+8)
    return rescale(center, work.m+8-p)


def _linear(v, err):
    """Strict dominance over the constant, higher terms and model error."""
    return len(v) > 1 and peak(v[1]) > norm(v[0])+weight(v[2:])+err


def _value_slope(v, x, p):
    """Simultaneous Horner on the fixed grid, rounding after products."""
    f, df = v[-1], ZERO
    for k in range(len(v)-2, -1, -1):
        u, w = times(df, x, p)
        df = (u+f[0], w+f[1])
        u, w = times(f, x, p)
        f = (u+v[k][0], w+v[k][1])
    return f, df


def _polish(v, err, level, work):
    """Optional bounded Newton shortcut after a certified coarse count.

    The return value is a point in the normalized parent coordinate.
    A small disk there must itself have a strict linear-term count.
    """
    p = work.precision
    unit = 1 << p
    shift = work.m+2-level   # h/R
    if shift < 4:
        return None
    x = ZERO
    for _ in range(4+work.m.bit_length()):
        f, df = _value_slope(v, x, p)
        if not peak(df):
            return None
        d = quotient(f, df, p)
        if norm(d) <= unit >> (shift+6):
            break
        x = x[0]-d[0], x[1]-d[1]
        if norm(x) > 7*unit//8:
            return None
    else:
        return None
    f, df = _value_slope(v, x, p)
    # x and the entire refined disk lie inside the parent unit disk.
    # The first derivative loses at most degree times the coefficient
    # error. Taylor terms of order >=2 cost <= d^2 * ||v|| * (h/R)^2.
    d = work.degree
    noise = err + 8*(d+1)**2
    higher = ((d*d*(weight(v)+err)) >> (2*shift))+1
    if norm(f)+noise+higher >= (peak(df)-d*noise) >> shift:
        return None
    return x


def _count(chart, reverse, work, stats, distinct, polish, native=None):
    stats.models += 1
    before = stats.cells
    p = work.precision
    xi = 1 << (p-work.accuracy)
    low = 1 << (p-work.m-work.slope-4)
    initial = _initial(chart.poly,work)
    # Limit successful early visits to the global duplicate index.
    # A miss simply continues subdivision to the guaranteed last level.
    early = 64*work.degree

    def accept(level, center):
        nonlocal early
        if level != work.m+2 and not early:
            return 0
        point = _original(center,chart,reverse,work)
        if point is None:
            return 0
        if level == work.m+2:
            stats.terminal += 1
        else:
            early -= 1
            stats.newton += 1
        if not distinct.add(point):
            stats.duplicates += 1
        elif chart.reflect and point[1] and len(distinct.points)<work.n:
            # Both endpoint multipliers are real. The conjugate chart
            # has the same enclosure and the same possible duplicates.
            if not distinct.add((point[0],-point[1])):
                stats.duplicates += 1
        return 2 if len(distinct.points)==work.n else 1

    if native is not None:
        native(initial,chart,work,stats,0,polish,accept)
        return
    todo = [(0,0,0,initial)]
    while todo:
        cell = todo.pop()
        level, i, j, v = cell
        _visit(stats, level)
        if _outside(i, j, level, chart):
            continue
        err = _uncertainty(level, work)
        tail = weight(v[1:])
        if norm(v[0])+tail+err < low:
            continue
        if peak(v[0]) > _half_weight(v)+err:
            stats.pellet += 1
            continue
        terminal = level == work.m+2
        if terminal or (polish and level >= 3):
            c = rescale((i, j), p-level)
            if _linear(v, err+xi) and _inside(c, 2-level, chart, work):
                delta = ZERO if terminal else _polish(v, err+xi, level, work)
                if delta is not None:
                    dx, dy = rescale(delta, 2-level)
                    action = accept(level,(c[0]+dx,c[1]+dy))
                    if action == 2:
                        return
                    if action:
                        continue
        if terminal or _empty(v, err, work, stats):
            continue
        todo.extend(_children(cell, work))
    if stats.cells-before > work.cells:
        raise ArithmeticError("root subdivision exceeded its packing bound")


def _finish(points, exp, offset, bits, stats, method):
    from flint import acb, arb
    roots = [acb(arb((x, exp)), arb((y, exp))) for x, y in points]
    if not all(v.is_exact() and v.is_finite() for v in roots):
        raise ArithmeticError("inexact dyadic conversion")
    return Restart([acb(0)]*offset+roots, math.ldexp(1., -bits), stats, method)


def solve_integer(a, bits=34, *, polish=True, span=None, disks=True,
                  native_disks=True, native_cells=True, cover=True, bitwise=None):
    """Deterministic terminal solver. Caller supplies ascending binary64 data.

    The optional span exercises the angular FFT at small n. Disabling
    polish runs the complete bisection even for easy, isolated roots.
    Set disks=False to exercise both parameter selectors and subdivision
    while retaining local Newton acceleration. Set native_disks=False
    to compare the reference Python and native integer disk recurrences.
    Set cover=False to bypass just the short angular disk pass.
    Use native_cells=False to force the portable subdivision kernels,
    or "exact" for the corresponding native cells without the extra
    64-bit exclusion and half-disk tests. Set native_cells="words"
    to force the multiscale traversal at all degrees. "words-exact"
    disables screening there and "words-python" also disables the
    native traversal to provide an independent reference. The default
    uses it for local models beyond the short-kernel degree cap.
    bitwise=True selects the grouped angular transform and asymmetric
    cell translations, subject to bounded native accelerators. This is
    automatic above 2**22. To test the complete portable schedule at
    any size use disks=False, native_cells="words-python", bitwise=True.
    """
    a = list(map(complex, a))
    if not a or not a[-1] or any(not math.isfinite(x)
                                 for v in a for x in (v.real, v.imag)):
        raise ValueError("expected finite coefficients with nonzero leading term")
    if not isinstance(bits, int) or not 1 <= bits <= 1074:
        raise ValueError("expected 1 to 1074 bits")
    offset = next(i for i, v in enumerate(a) if v)
    stats = RestartStats()
    from flint import acb
    if offset == len(a)-1:
        return Restart([acb(0)]*offset, 0., stats, "monomial")
    row = _integers(a[offset:])
    back = row[::-1]
    tau = max(map(peak, row)).bit_length() - min(peak(row[0]), peak(row[-1])).bit_length()+3
    work = plan(len(row)-1, bits, tau, span=span)
    if bitwise is None:
        bitwise = work.n > (1 << 22)
    if bitwise:
        work = replace(work,bitwise=True)
    stats.budget = work
    if (disks and cover and native_disks and native_cells is True and
            polish and span is None and work.n >= 128):
        # No separation bound is presumed. Count disjoint root witnesses
        # on a single fixed perturbation using shorter angular models.
        from dyadic_trial import attempt
        result = attempt(row, offset, work)
        if result is not None:
            return result
    # This quadratic shortcut has its own n=O(L) work limit. A
    # shorter Taylor model need not disable it on moderate degrees.
    disk_limit = min(8192,64*(bits+tau+work.t+16))
    if disks and polish and span is None and work.n <= disk_limit:
        from dyadic_disks import try_disks
        attempt = try_disks(row, work, stats, native=native_disks)
        if attempt is not None:
            points, places = attempt
            return _finish(points,-places,offset,bits,stats,"integer-disks")
    native = None
    if native_cells in ("words","words-exact","words-python"):
        native = native_cells
    elif native_cells:
        from dyadic_cells import available, traverse
        native = "auto"
        if available(work,rings=True):
            if native_cells == "exact":
                from functools import partial
                native = partial(traverse,screen=False)
            else:
                native = traverse
    t0 = _choose(row, (ZERO, ZERO), 0, work, stats, native)
    t1 = _choose(back, (ZERO, t0), 1, work, stats, native)
    distinct = _Distinct(work)
    for reverse, coeffs, shifts in ((False, row, (t0, t1)), (True, back, (t1, t0))):
        native_rings = native is not None and not (work.bitwise and native=="words-python")
        for chart in _charts(coeffs, shifts, work, native_rings):
            local, kernel = _local_budget(chart, work, native)
            _count(chart, reverse, local, stats, distinct, polish, kernel)
            if len(distinct.points) == work.n:
                return _finish(distinct.points,-work.m-8,offset,bits,stats,"integer")
    raise ArithmeticError("incomplete deterministic disk cover")
