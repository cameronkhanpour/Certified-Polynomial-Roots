"""Certify a bijection with the roots of the original binary64 polynomial.

Fixed-budget ball evaluation on grouped annuli.
An inconclusive check raises ArithmeticError. It does not prove inaccuracy.
"""
from collections import defaultdict
from dataclasses import dataclass
import ctypes as ct
import math

import numpy as np
from flint import acb, acb_poly, arb, ctx

from verify_roots import _upper


@dataclass
class ForwardBound:
    relative: float
    bands: int
    widths: int
    fft_points: int
    precision: int


def _jobs(a, z, height):
    n = len(a)-1
    scale = 1 << n.bit_length()
    x, y = [], []
    for j, c in enumerate(a):
        if not c:
            continue
        value = (math.frexp(max(abs(c.real), abs(c.imag)))[1]-1)*scale
        while len(x) >= 2:
            if (y[-1]-y[-2])*(j-x[-1]) > (value-y[-1])*(x[-1]-x[-2]):
                break
            x.pop()
            y.pop()
        x.append(j)
        y.append(value)

    points = []
    unit = scale/arb(2).log()
    for j, c in enumerate(z):
        log = abs(acb(c)).log()*unit
        t = round(float(log.mid()))
        if not abs(log-t) <= 1:
            raise ArithmeticError("could not enclose the target radius")
        points.append((t, j))

    # The first and last vertices within height of the maximum
    # both move monotonically as the tilt t/scale increases.
    lo = hi = peak = 0
    jobs = defaultdict(list)
    for t, idx in sorted(points):
        def score(i):
            return y[i]+x[i]*t

        while peak+1 < len(x) and score(peak+1) >= score(peak):
            peak += 1
        best = score(peak)
        cut = best - height*scale
        while lo < peak and score(lo) < cut:
            lo += 1
        hi = max(hi, peak)
        while hi+1 < len(x) and score(hi+1) >= cut:
            hi += 1
        left, right = x[lo], x[hi]
        if lo:
            left -= (score(lo)-cut)*(x[lo]-x[lo-1]) // (score(lo)-score(lo-1))
        if hi+1 < len(x):
            right += (score(hi)-cut)*(x[hi+1]-x[hi]) // (score(hi)-score(hi+1))
        width = 1 << (right-left).bit_length()
        step = 12*scale//width
        jobs[width, 12*((t+step//2)//step)].append((idx, left, right, t, best))
    return jobs, scale


class _Horner:
    """Chunked evaluation prevents exponential inflation of rectangular balls."""

    def __init__(self, a, lo, hi, kernel=None):
        self.center = lo
        self.data = np.ascontiguousarray(a[lo:hi+1], dtype=np.complex128)
        self.blocks = []
        self.kernel = kernel
        self.parts = (ct.c_double*8)()
        self.bounds = (ct.c_double*2)()

    def _first_pair(self, c):
        m = len(self.data)
        if self.kernel is None or self.kernel[0](m, self.data.ctypes.data, c.real, c.imag,
                                                self.parts, self.bounds):
            return None
        a, b, e, f, g, h, i, j = self.parts
        weight, low = self.bounds
        error = arb(weight)*arb((m, -95)) + arb(low)*arb((1, -48))
        return ((acb(a, b)+acb(e, f), error), (acb(g, h)+acb(i, j), m*error))

    def _deep(self, c):
        mass = ct.c_double()
        if self.kernel[2](len(self.data), self.data.ctypes.data, c.real, c.imag,
                          self.parts, ct.byref(mass)):
            return None
        a, b, e, f, g, h = self.parts[:6]
        return acb(a, b)+acb(e, f)+acb(g, h), arb(mass.value)*arb((1, -46))

    def jet(self, c):
        quick = self._first_pair(c)
        if (quick is not None and not (quick[0][1]*256 < quick[0][0].abs_lower()
                                       or quick[0][1]*2**48 < quick[1][0].abs_lower())
                and quick[1][1]*2**16 < quick[1][0].abs_lower()):
            value = self._deep(c)
            if value is not None:
                quick = value, quick[1]
        order = 0
        # Escalate when the error could affect both the leading digits
        # of the value and the low bits of a Newton correction.
        if (quick is not None and (quick[0][1]*256 < quick[0][0].abs_lower()
                                    or quick[0][1]*2**48 < quick[1][0].abs_lower())):
            mass = arb(self.bounds[0])
            yield from quick
            order = 2
            m = len(self.data)
            while order <= 8 and not self.kernel[1](m, self.data.ctypes.data, c.real,
                                                    c.imag, order, self.parts):
                value = acb(self.parts[0], self.parts[1])
                yield value, mass*arb((m**(order+1), -47))
                order += 1
        if not self.blocks:
            for k in range(0, len(self.data), 64):
                piece = [acb(complex(x)) for x in self.data[k:k+64]]
                self.blocks.append((k, piece, [acb_poly(piece)]))
        # Derivatives with respect to log(z), applied to p(z) / z**center.
        w = acb(c)
        # The highest set bit chooses a precomputed power. The
        # multiplication tree has logarithmic depth and linear size.
        factors = [acb(1)]
        while len(factors) < len(self.blocks):
            k = len(factors)
            power = w**(64*k)
            factors.extend([power*v for v in factors[:len(self.blocks)-k]])
        while True:
            total = acb(0)
            for (shift, piece, polys), factor in zip(self.blocks, factors):
                while order >= len(polys):
                    power = len(polys)
                    polys.append(acb_poly([v*(j+shift)**power for j, v in enumerate(piece)]))
                total += polys[order](w)*factor
            yield total, arb(0)
            order += 1


class _Grid:
    """Moments on one annulus. Signed DFT indices are taken modulo size."""

    def __init__(self, a, lo, hi, width, tilt, modes):
        self.size = size = 1 << (hi-lo).bit_length()
        self.center = (lo+hi)//2
        self.half = max(1, hi-self.center)
        self.radius = arb(2)**(arb(tilt)/width)
        self.modes = modes
        moments = [acb(0)]*size
        multipliers = [arb(0)]*size
        for k in range(lo, hi+1):
            j = k-self.center
            moments[j % size] = acb(a[k]) * self.radius**j
            multipliers[j % size] = arb(j)/self.half
        self.mass = sum(v.abs_upper() for v in moments)
        self.grids = []
        for k in range(modes):
            self.grids.append(acb.dft(moments))
            if k+1 < modes:
                moments = [b*x/(k+1) for b, x in zip(moments, multipliers)]
        self.cache = {}

    def jet(self, c):
        i = round(-math.atan2(c.imag, c.real)*self.size/math.tau) % self.size
        if i not in self.cache:
            omega = (acb(-2*i)/self.size).exp_pi_i()
            self.cache[i] = self.radius*omega, [acb_poly([g[i] for g in self.grids])]
        base, polys = self.cache[i]
        t = self.half*(acb(c)/base).log()
        rho = t.abs_upper()
        if not rho <= 8:
            raise ArithmeticError("could not bound the local Taylor argument")
        for order in range(self.modes-8):
            if order >= len(polys):
                polys.append(polys[-1].derivative())
            m = self.modes-order
            factor = self.half**order
            error = self.mass*rho**m/math.factorial(m)/(1-rho/(m+1))
            yield polys[order](t)*factor, error*factor


def _kernel(library):
    if (library is None or not hasattr(library.lib, "polyroots_compensated_jet")
            or not hasattr(library.lib, "polyroots_jet_moment")
            or not hasattr(library.lib, "polyroots_jet_deep")):
        return None
    f = library.lib.polyroots_compensated_jet
    f.argtypes = [ct.c_int, ct.c_void_p, ct.c_double, ct.c_double, ct.c_void_p, ct.c_void_p]
    f.restype = ct.c_int
    # Probe for the required IEEE arithmetic and compiler options.
    sample = (ct.c_double*2)(1., 0.)
    if f(1, sample, 1., 0., (ct.c_double*8)(), (ct.c_double*2)()):
        return None
    moment = library.lib.polyroots_jet_moment
    moment.argtypes = [ct.c_int, ct.c_void_p, ct.c_double, ct.c_double, ct.c_int, ct.c_void_p]
    moment.restype = ct.c_int
    deep = library.lib.polyroots_jet_deep
    deep.argtypes = f.argtypes
    deep.restype = ct.c_int
    return f, moment, deep


def _tables(a, z, height, modes, direct, kernel=None):
    jobs, scale = _jobs(a, z, height)
    for (width, tilt), group in jobs.items():
        lo = min(r[1] for r in group)
        hi = max(r[2] for r in group)
        if hi-lo+1 > 4*width+1:
            raise ArithmeticError("unexpectedly wide annulus")
        # Bound the direct cost across all slices by a logarithmic
        # number of points times the linear total width.
        cutoff = direct if kernel is None else max(direct, 640*len(a).bit_length())
        if hi-lo < direct or len(group) <= cutoff:
            table = _Horner(a, lo, hi, kernel)
        else:
            table = _Grid(a, lo, hi, width, tilt, modes)
        table.lo, table.hi = lo, hi
        yield table, group, scale, hi-lo+1


def _disk(jet, n, mass, tail, height, derivatives):
    v, verr = next(jet)
    dv, derr = next(jet)
    p = (v.abs_upper()+verr+tail).upper()
    d = (dv.abs_lower()-derr-n*tail).lower()
    if not (p.is_finite() and d > 0):
        raise ArithmeticError("no derivative lower bound")
    h = (2*p/d+arb((1, 4-height))).upper()
    if not 2*n*h <= 1:
        raise ArithmeticError("large Newton correction")
    # Rouche on |u| = h, with z = c*exp(u). Pay for high derivatives
    # only when the elementary curvature bound is inconclusive.
    bound = p
    for k in range(2, derivatives+2):
        if bound + (n*h)**k*mass < h*d:
            return h
        if k <= derivatives:
            value, error = next(jet)
            bound += (value.abs_upper()+error+n**k*tail)*h**k/math.factorial(k)
    raise ArithmeticError("could not isolate a root")


def _certified_radius(table, c, t, best, scale, n, height, derivatives):
    exponent = (best-table.center*t+scale-1)//scale + 1
    mass = 3*(n+1)*arb((1, exponent))
    tail = mass*arb((1, -height))
    return _disk(table.jet(c), n, mass, tail, height, derivatives)


def _conclude(z, widest, tolerance):
    _separate(z, widest)
    relative = _upper(widest/(1-widest))
    if not relative <= tolerance:
        raise ArithmeticError(f"relative distance bound {relative:.4g} exceeds tolerance")
    return relative


def _floor_dyadic(x, e):
    """Exact floor of a binary64 component divided by 2**e."""
    num, den = x.as_integer_ratio()
    return num//(den << e) if e >= 0 else (num << -e)//den


def _separate(z, h):
    """Reject close neighbors conservatively using exact dyadic square bins."""
    m, e = h.man_exp()
    power = int(e) + int(m).bit_length()  # h <= 2**power
    if power > -5:
        raise ArithmeticError("disks too large for separation test")
    scaled = [(math.frexp(max(abs(c.real), abs(c.imag)))[1]-1, j) for j, c in enumerate(z)]
    bins = set()
    for band, j in sorted(scaled):
        c = z[j]
        for level in (band, band+1):
            shift = level+power+3
            x, y = _floor_dyadic(c.real, shift), _floor_dyadic(c.imag, shift)
            if level == band and any((band, x+dx, y+dy) in bins for dx in (-1, 0, 1)
                                     for dy in (-1, 0, 1)):
                raise ArithmeticError("root disks may overlap")
            bins.add((level, x, y))


def certify_forward(a, roots, *, tolerance=1e-10, height=112, modes=64, direct=96,
                    derivatives=4, library=None):
    """Certify |c-zeta|/|zeta| for a bijection with the original roots.

    A disk must contain exactly one root. Strip known zero roots, or
    apply this separately to exact square-free groups for multiplicities.
    'direct' is a fixed cutoff for small windows or small batches.
    Pass a recovery.Library to try compensated C jets on direct groups.
    """
    a = list(map(complex, a))
    z = list(map(complex, roots))
    if (not a or len(z) != len(a)-1 or not a[-1] or not np.all(np.isfinite(a))
            or not np.all(np.isfinite(z))):
        raise ValueError("expected finite coefficients and a complete finite list")
    if not (0 < tolerance < 1 and height >= 32 and modes >= 16 and direct >= 1
            and 1 <= derivatives < modes-8):
        raise ValueError("invalid checking budget or tolerance")
    start = next(i for i, v in enumerate(a) if v)
    if sum(c == 0 for c in z) != start:
        raise ValueError("incorrect count of origin roots")
    a = a[start:]
    z = [c for c in z if c]
    n = len(z)
    if not n:
        return ForwardBound(0., 0, 0, 0, 0)
    if len(set(z)) != n:
        raise ArithmeticError("duplicate nonzero centers cannot isolate distinct roots")

    with ctx.workprec(height + 64):
        widest = arb(0)
        bands = widths = fft = 0
        for table, group, scale, length in _tables(a, z, height, modes, direct, _kernel(library)):
            bands += 1
            widths += length
            if isinstance(table, _Grid):
                fft += len(group)
            for j, _, _, t, best in group:
                try:
                    h = _certified_radius(table, z[j], t, best, scale, n, height, derivatives)
                except ArithmeticError as exc:
                    raise ArithmeticError(f"{exc} at candidate {j}") from exc
                widest = max(widest, h)
        relative = _conclude(z, widest, tolerance)
        return ForwardBound(relative, bands, widths, fft, ctx.prec)


def _groups(z, exponent):
    """Propose groups on a relative dyadic mesh. No assumption of correctness."""
    bins = {}
    groups = []
    for band, c in sorted(((math.frexp(max(abs(c.real), abs(c.imag)))[1]-1, c)
                           for c in z), key=lambda pair: pair[0]):
        shift = exponent+band
        x = _floor_dyadic(c.real, shift)
        y = _floor_dyadic(c.imag, shift)
        near = (bins.get((band, x+dx, y+dy)) for dx in (-1, 0, 1) for dy in (-1, 0, 1))
        k = next((index for index in near if index is not None), None)
        if k is not None:
            groups[k].append(c)
        else:
            bins[band, x, y] = len(groups)
            bins[band+1, x//2, y//2] = len(groups)
            groups.append([c])
    return groups


def _count_disk(table, c, t, best, scale, n, height, m, exponent):
    """A single dominating Taylor coefficient certifies the count m."""
    high = (best-table.center*t+scale-1)//scale+1
    mass = 3*(n+1)*arb((1, high))
    tail = mass*arb((1, -height))
    jet = table.jet(c)
    order = 2*m+3
    bounds = []
    for j in range(order+1):
        v, err = next(jet)
        noise = err+n**j*tail
        if j == m:
            lead = (v.abs_lower()-noise)/math.factorial(j)
            bounds.append(arb(0))
        else:
            bounds.append((v.abs_upper()+noise)/math.factorial(j))
    # First try a roundoff-scale disk, then larger ones up to the budget.
    for e in range(min(-55, exponent), exponent+1):
        h = arb((1, e))
        if not 2*n*h <= 1:
            break
        rhs = sum(b*h**j for j, b in enumerate(bounds))+(n*h)**(order+1)*mass
        if lead*h**m > rhs:
            return h
    raise ArithmeticError("inconclusive root count in a cluster")


def certify_clusters(a, roots, *, tolerance=1e-10):
    """Bound relative forward error with disjoint disks of capacity up to 8.

    Supply nonzero endpoints, no zero roots. A count of m proves a
    matching for m candidates but does not imply a multiple root.
    """
    a = list(map(complex, a))
    z = list(map(complex, roots))
    n = len(z)
    if (not n or len(a) != n+1 or not a[0] or not a[-1] or 0j in z
            or not np.all(np.isfinite(a)) or not np.all(np.isfinite(z))
            or not 0 < tolerance < 1):
        raise ValueError("expected nonzero endpoints and nonzero finite points")
    exponent = min(math.frexp(tolerance)[1]-4, -7)
    groups = _groups(z, exponent)
    m = max(map(len, groups))
    if not 2 <= m <= 8:
        raise ArithmeticError("no small candidate clusters")
    centers = [g[0] for g in groups]
    height = 64+m*max(55, -exponent)
    modes = max(80, (height+60)//3)
    with ctx.workprec(height+64):
        widest = arb(0)
        relative = 0.
        for table, group, scale, _ in _tables(a, centers, height, modes, 96):
            for j, _, _, t, best in group:
                c = centers[j]
                points = groups[j]
                if len(points) == 1:
                    h = _certified_radius(table, c, t, best, scale, n, height, 4)
                else:
                    h = _count_disk(table, c, t, best, scale, n, height, len(points), exponent)
                spread = max((acb(v)-acb(c)).abs_upper() for v in points)/acb(c).abs_lower()
                relative = max(relative, _upper((spread+h)/(1-h)))
                widest = max(widest, h)
        _separate(centers, widest)
        if relative > tolerance:
            raise ArithmeticError("candidate cluster exceeds forward tolerance")
    return relative
