"""An independent, guarded-precision backward solver.

Short exponential Taylor models overlap in log-polar coordinates.
Only disks with a verified count for the *same* dyadic polynomial q
may contribute to the final list. Disjointness and degree certify the
list, even on a poorly conditioned draw. No large global root solver
is called. This is a reference implementation, not the C fast path.
"""
from dataclasses import dataclass
import math
import random

from flint import acb, acb_poly, arb, arb_poly, ctx

from chart_cover import cover, heights
from ordered_keys import OrderedKeys
from perturbation import grid_plan


def _two(e):
    return arb((1, e))


@dataclass(frozen=True)
class Budget:
    span: int
    m: int
    accuracy: int
    height: int
    degree: int
    precision: int
    curvature: int


def budget(n, bits=34, span=16, support="grouped"):
    if (not isinstance(bits, int) or bits < 1 or n < 1 or
            not isinstance(span, int) or span < 1 or span & (span-1)):
        raise ValueError("expected positive degree, bits, and power-of-two span")
    t = n.bit_length()
    extra = {"grouped": 19, "three": 15, "two": 19}
    if support not in extra:
        raise ValueError("expected 'grouped', 'three' or 'two'")
    j = bits + 2*t + extra[support]
    curvature = t + 2*span + 2*span.bit_length() + 6
    m = j + t + curvature + 12
    accuracy = m + j + t + 18
    return _model_budget(t, span, m, accuracy, curvature)


def _model_budget(t, span, m, accuracy, curvature):
    """Choose degree and arithmetic precision for the given error target."""
    height = accuracy + 4*span + t + 8
    # Uniform exponential series tail on the unit disk.
    degree = span
    num = (1 << (accuracy+t+2*span+6))*span**(degree+1)
    den = math.factorial(degree+1)
    while num > den:
        degree += 1
        num *= span
        den *= degree+1
    return Budget(span, m, accuracy, height, degree,
                  accuracy + 2*t + 96, curvature)


@dataclass
class Statistics:
    trials: int = 0
    bands: int = 0
    charts: int = 0
    direct: int = 0
    models: int = 0
    cells: int = 0
    deep: int = 0
    scouts: int = 0
    accepted: int = 0
    duplicates: int = 0


@dataclass
class AnnularRoots:
    # Exact dyadic real and imaginary components, possibly outside binary64.
    roots: list
    nearby: list
    normwise: arb
    envelope: arb
    relative_to_nearby: arb
    stats: Statistics


def _draw(a, groups, w, bits, rng):
    q = [acb(z) for z in a]
    for group in groups:
        t = (2*rng.randrange(1 << w)-(1 << w))
        factor = 1 + arb((t, -bits-2-w))
        for k in group:
            q[k] *= factor
    if any(not v.is_exact() for v in q):
        raise ArithmeticError("insufficient precision for an exact draw")
    return q


def _exponent(x):
    m, e = x.man_exp()
    return int(e) + abs(int(m)).bit_length() - 1


def _coordinate(x, e):
    a, b = x.man_exp()
    return int(a) << (int(b)-e) if b >= e else int(a) >> (e-int(b))


class _Centers:
    """Store disjoint disks of radii 4h|z|, h = 2**(-m)."""

    def __init__(self, m):
        self.m = m
        self.occupied = OrderedKeys()
        self.roots = []

    def insert(self, z):
        if not z.is_exact() or z.is_zero() or not z.is_finite():
            raise ArithmeticError("expected a nonzero finite dyadic center")
        x, y = z.real, z.imag
        k = max(_exponent(v) for v in (x, y) if not v.is_zero())
        for b in (k, k-1, k+1):
            e = b + 6 - self.m
            i, j = _coordinate(x, e), _coordinate(y, e)
            if b == k:
                key = (b, i, j)
            for u in (i-1, i, i+1):
                for v in (j-1, j, j+1):
                    if (b, u, v) in self.occupied:
                        return False
        self.occupied.add(key)
        self.roots.append(z)
        return True


def _radius(band):
    n, d = divmod(band.index, band.scale)
    return _two(n) if not d else _two(n)*(_two(1)**(arb(d)/band.scale))


def _window(q, y, band):
    s, p = band.scale, band.peak
    radius = _radius(band)
    c = [q[k]*_two(-y[p])*radius**(k-p) for k in range(band.lo, band.hi+1)]
    if not all(z.abs_upper() <= 4 for z in c):
        raise ArithmeticError("normalization failed")
    x = [arb(k-p)/s for k in range(band.lo, band.hi+1)]
    return c, x


def _moments(c, x, band, work):
    """Fold frequencies modulo N, then obtain all angular jets by FFT."""
    n = 4*band.scale
    row = [[(k-band.peak) % n, t, z] for k, (z, t) in
           enumerate(zip(c, x), band.lo) if not z.is_zero()]
    jets = [[] for _ in range(n)]
    zero = acb(0)
    for degree in range(work.degree+1):
        vector = [zero]*n
        for entry in row:
            i, x, term = entry
            vector[i] = vector[i] + term
            entry[2] = term*x/(degree+1)
        for jet, coefficient in zip(jets, acb.dft(vector)):
            jet.append(coefficient)
    return jets


def _model(jet, work):
    """Round to a dyadic polynomial and charge all rounding errors."""
    tiny = _two(-work.accuracy-len(jet).bit_length()-6)
    coeff, err, curvature = [], arb(0), arb(0)
    for k, ball in enumerate(jet):
        x, y = ball.real.mid(), ball.imag.mid()
        c = acb(0 if abs(x) <= tiny else x, 0 if abs(y) <= tiny else y)
        err += (ball-c).abs_upper()
        curvature += (k*(k-1))*c.abs_upper()
        coeff.append(c)
    if not (err <= _two(-work.accuracy-1) and curvature <= _two(work.curvature)):
        raise ArithmeticError("insufficient precision for Taylor models")
    return acb_poly(coeff)


def _normalized(q, y):
    return [complex(c*_two(-v)) if v is not None else 0j for c, v in zip(q, y)]


def _guesses(normal, y, band):
    """Speculate with short double jets. Missing any zero here is safe."""
    import numpy as np
    s, p = band.scale, band.peak
    n = 4*s
    # All retained coefficients have modulus <= 4 after normalization.
    c = [z*2.0**((y[k]-y[p])+((k-p)*band.index)/s) if z else 0j
         for k, z in enumerate(normal[band.lo:band.hi+1], band.lo)]
    if not any(c):
        return None
    d = np.arange(band.lo-p, band.hi-p+1)
    order = np.arange(1, 57)[:, None]
    with np.errstate(all="ignore"):
        terms = np.empty((57, len(c)), dtype=np.complex128)
        terms[0] = c
        terms[1:] = (d/s)/order
        np.cumprod(terms, axis=0, out=terms)
        folded = np.zeros((57, n), dtype=np.complex128)
        for start in range(0, len(c), n):
            r = slice(start, start+n)
            folded[:, d[r] % n] += terms[:, r]
        jets = np.fft.fft(folded, axis=1)
        # Most charts in a thinly populated annulus contain no roots.
        # Only use this filter in the optional guessing pass.
        bounds = np.abs(jets) * .90**np.arange(57)[:, None]
        active = np.flatnonzero(bounds[0] <= np.sum(bounds[1:], axis=0))
        proposals = [None]*n
        for k in active:
            cutoff = bounds[:, k].max()*1.e-14
            good = np.flatnonzero(bounds[:, k] > cutoff)
            if len(good) == 0 or good[-1] == 0:
                continue
            try:
                guesses = np.roots(jets[:good[-1]+1, k][::-1])
            except (np.linalg.LinAlgError, ValueError, FloatingPointError):
                continue
            values = [complex(v) for v in guesses if
                      abs(v.real) <= .38 and abs(v.imag) <= .815]
            if values:
                proposals[int(k)] = values
        return proposals if any(proposals) else None


class _Local:
    def __init__(self, band, index, work, stats):
        self.band, self.index = band, index
        self.work, self.stats = work, stats
        self.h = _two(-work.m)
        self.allowance = _two(-work.accuracy) + _two(work.curvature-2*work.m)
        self.limit = arb(15)/16
        self.omega = acb(arb(-index)/(2*band.scale)).exp_pi_i()

    def certificate(self, v, data=None):
        """Return a certified center in the original z coordinates."""
        if not v.abs_upper() <= self.limit:
            return None
        a, b = self.pair(v) if data is None else data
        if not a.abs_upper()+self.allowance < self.h*b.abs_lower():
            return None
        z = _radius(self.band)*self.omega*(v/self.band.scale).exp()
        c = z.mid()
        if (z-c).abs_upper() <= self.h*c.abs_lower()/4 and not c.is_zero():
            return c
        return None

    def refine(self, guess):
        """Acceleration only. Every proposed answer uses certificate()."""
        v = acb(guess).mid()
        for _ in range(8+self.work.m.bit_length()):
            if not v.abs_upper() <= 1:
                return None
            a, b = self.pair(v)
            if b.contains(0):
                return None
            if a.abs_upper() < self.h*b.abs_lower():
                z = self.certificate(v, (a, b))
                if z is not None:
                    return v, z
            v = (v-a/b).mid()
        return None


class _Direct(_Local):
    """Evaluate the retained exponential sum directly in sparse bands."""
    def __init__(self, a, b, *args):
        super().__init__(*args)
        self.a, self.b = a, b

    def pair(self, v):
        x = self.omega*(v/self.band.scale).exp()
        # A long complex interval Horner evaluation can amplify
        # rectangular widths by nearly sqrt(2) per multiply.
        a, b = acb(0), acb(0)
        for i, (p, t) in enumerate(zip(self.a, self.b)):
            scale = x**(self.band.lo-self.band.peak+64*i)
            a += scale*p(x)
            b += scale*t(x)
        return a, b


class _Chart(_Local):
    def __init__(self, model, *args):
        super().__init__(*args)
        self.model, self.derivative = model, model.derivative()

    def pair(self, v):
        return self.model(v), self.derivative(v)

    def subdivide(self):
        """Find nearby model zeros. Keep children of any unresolved box."""
        if self.model.degree() <= 0:
            return
        c = self.model.coeffs()
        # Taylor majorant for the second and higher terms on a disk.
        second = arb_poly([(j*(j-1)//2)*c[j].abs_upper() for j in range(2, len(c))])
        work = self.work
        pending = [(0, 0)]
        for depth in range(work.m+8):
            if not pending:
                break
            self.stats.deep = max(self.stats.deep, depth)
            self.stats.cells += len(pending)
            half = _two(-depth)
            radius = 2*half
            survivors = []
            for i, j in pending:
                v = acb(i*half, j*half)
                if depth == work.m+7:
                    with ctx.workprec(work.precision+4*work.degree):
                        z = self.certificate(v)
                    if z is not None:
                        yield z
                    continue
                a, b = abs(self.model(v)), radius*abs(self.derivative(v))
                tail = radius**2*second(v.abs_upper()+radius)
                if a > b + tail:
                    continue
                linear = b > a + tail
                if not linear and depth >= 3:
                    # A tighter test in a chart with severe cancellation.
                    shift = self.model(acb_poly([v, radius])).coeffs()
                    a, b = abs(shift[0]), abs(shift[1])
                    tail = sum(u.abs_upper() for u in shift[2:])
                    if a > b + tail:
                        continue
                    linear = b > a + tail
                if linear:
                    result = self.refine(v)
                    if result is not None and (result[0]-v).abs_upper()+self.h < radius:
                        # The larger disk contains exactly one model zero.
                        # It must be the one in the small certified disk.
                        yield result[1]
                        continue
                survivors.append((i, j))
            cap = 512*work.degree**3
            if len(survivors) > cap:
                survivors = _prune_exact(c, survivors, depth)
                if len(survivors) > cap:
                    raise ArithmeticError("model-zero packing failed")
            pending = []
            for i, j in survivors:
                for x in (2*i-1, 2*i+1):
                    if 64*(abs(x)-1) > 23 << (depth+1):
                        continue
                    for y in (2*j-1, 2*j+1):
                        if 64*(abs(y)-1) <= 51 << (depth+1):
                            pending.append((x, y))


def _shift_exact(ints, i, j, depth):
    """Horner in Z[i][X] at (i+j*sqrt(-1)+2X)/2**depth, clearing denominators."""
    f = [ints[-1]]
    for k, (a, b) in enumerate(reversed(ints[:-1]), start=1):
        g = [(i*u-j*v, i*v+j*u) for u, v in f]
        g.append((0, 0))
        for r, (u, v) in enumerate(f, start=1):
            g[r] = (g[r][0]+2*u, g[r][1]+2*v)
        g[0] = (g[0][0]+(a << (depth*k)), g[0][1]+(b << (depth*k)))
        f = g
    return f


def _prune_exact(coeff, squares, depth):
    """Integer Taylor shifts for a crowded frontier, with no rounding."""
    e = min(int(t.man_exp()[1]) for z in coeff for t in (z.real, z.imag) if not t.is_zero())
    ints = [(_coordinate(z.real, e), _coordinate(z.imag, e)) for z in coeff]
    keep = []
    for i, j in squares:
        f = _shift_exact(ints, i, j, depth)
        if max(map(abs, f[0])) <= sum(abs(u)+abs(v) for u, v in f[1:]):
            keep.append((i, j))
    return keep


def _propose(q, y, bands, work, stats, scout, *, seeds=None):
    normal = _normalized(q, y) if scout and seeds is None else None
    for band in bands:
        if seeds is not None:
            values = seeds.get(band)
            if not values:
                continue
            guesses = [values.get(k) for k in range(4*band.scale)]
        else:
            guesses = _guesses(normal, y, band) if scout else None
        if scout and not guesses:
            continue
        c, x = _window(q, y, band)
        count = sum(len(g) for g in guesses if g) if scout else 0
        stats.scouts += count
        if scout and count <= work.degree:
            product = [u*v for u, v in zip(c, x)]
            a = [acb_poly(c[j:j+64]) for j in range(0, len(c), 64)]
            b = [acb_poly(product[j:j+64]) for j in range(0, len(c), 64)]
            for k, values in enumerate(guesses):
                if not values:
                    continue
                local = _Direct(a, b, band, k, work, stats)
                stats.direct += 1
                for v in values:
                    result = local.refine(v)
                    if result is not None:
                        yield result[1]
            continue
        for k, jet in enumerate(_moments(c, x, band, work)):
            if scout and not guesses[k]:
                continue
            chart = _Chart(_model(jet, work), band, k, work, stats)
            stats.models += 1
            if scout:
                for v in guesses[k]:
                    result = chart.refine(v)
                    if result is not None:
                        yield result[1]
            else:
                yield from chart.subdivide()


def _search(q, y, bands, work, stats, scout):
    centers = _Centers(work.m)
    for guess in ((True, False) if scout else (False,)):
        for z in _propose(q, y, bands, work, stats, guess):
            if centers.insert(z):
                stats.accepted += 1
                if len(centers.roots) == len(q)-1:
                    return centers.roots
            else:
                stats.duplicates += 1
    return None


def solve_annular(a, *, bits=34, attempts=4, seed=None, span=16, scout=True,
                  support="grouped"):
    """Solve in ascending order, retaining guard bits in the result.

    Both global coefficient errors are bounded by 2**(-bits) for the
    binary64 input. The relative root bound applies to result.nearby,
    which retains the original leading coefficient. The default random
    source is the system source. A fixed seed is for reproducible tests.
    The support schemes 'grouped', 'three' and 'two' use at most four,
    three and two independent real draws, respectively. Disable scouting
    to avoid even the small NumPy companion guesses.
    A finite budget can be exhausted. ArithmeticError reports failure.
    """
    a = list(map(complex, a))
    if (not a or not a[-1] or any(not (math.isfinite(z.real) and math.isfinite(z.imag))
                                   for z in a)):
        raise ValueError("expected finite coefficients with a nonzero leading term")
    if not isinstance(attempts, int) or attempts < 1:
        raise ValueError("expected a positive integer trial budget")
    offset = next(i for i, z in enumerate(a) if z)
    a = a[offset:]
    n = len(a)-1
    work = budget(max(1, n), bits, span, support)
    stats = Statistics()
    zeros = [acb(0)]*offset
    if n == 0:
        with ctx.workprec(work.precision):
            return AnnularRoots(zeros, zeros+[acb(a[0])], arb(0), arb(0), arb(0), stats)
    y = heights(a)
    bands = cover(y, work.height, span)
    stats.bands, stats.charts = len(bands), sum(4*b.scale for b in bands)
    groups, w = grid_plan(a, support)
    rng = random.SystemRandom() if seed is None else random.Random(seed)
    with ctx.workprec(work.precision):
        delta, eta = _two(3-work.m), _two(-bits-2)
        bound = ((1+eta)*(1+n*delta)**n-1).upper()
        if not bound <= _two(-bits):
            raise ArithmeticError("insufficient output precision")
        for _ in range(attempts):
            stats.trials += 1
            q = _draw(a, groups, w, bits, rng)
            roots = _search(q, y, bands, work, stats, scout)
            if roots is not None:
                return AnnularRoots(zeros+roots, zeros+q, bound, bound, delta, stats)
    raise ArithmeticError(f"annular search exhausted {attempts} draws")


@dataclass
class HybridRoots:
    roots: list
    normwise: arb
    envelope: arb
    method: str
    verified_by: str
    annular: AnnularRoots = None


def solve_hybrid(a, *, bits=34, attempts=4, seed=None, library=None, packed=None,
                 deterministic=False):
    """Try checked bounded C first, then restart on the original input.

    Return exact dyadic centers in both paths. A missing C library is a
    configuration error. Use solve_annular() to run without the library.
    Pass the optional GMP check library as packed=... to bound the
    preliminary verification work. With no separate library= argument
    this first uses a single combined C call. On rejection with large
    exponent spread it also tries checked joins with scaled roots.
    Select deterministic=True to use the local exclusion algorithm on
    failure. It needs no seed or draws.
    """
    import numpy as np
    from checked_solve import solve_checked

    if (not isinstance(bits, int) or bits < 1 or
            not isinstance(attempts, int) or attempts < 1):
        raise ValueError("expected positive integer bits and attempts")
    a = np.asarray(a, dtype=np.complex128 if np.iscomplexobj(a) else np.float64)
    options = {} if library is None else {"library": library}
    if bits <= 53:
        if packed is not None:
            from packed_check import PackedVerifier
            options["verifier"] = (packed if isinstance(packed, PackedVerifier)
                                   else PackedVerifier(packed))
        try:
            if packed is not None and library is None:
                z, bounds, _ = options["verifier"].solve(a, tolerance=2.**-bits)
                with ctx.workprec(64):
                    return HybridRoots(list(map(acb, map(complex, z))),
                                       arb(bounds.normwise), arb(bounds.envelope),
                                       "checked C", bounds.label)
            result = solve_checked(a, tolerance=2.**-bits, **options)
        except ArithmeticError:
            if packed is not None and library is None:
                sizes = np.maximum(abs(a.real), abs(a.imag))
                if np.ptp(np.frexp(sizes[sizes > 0])[1]) > 128:
                    try:
                        z, e, r = options["verifier"].solve_scaled(a, tolerance=2.**-bits)
                    except ArithmeticError:
                        pass
                    else:
                        with ctx.workprec(64):
                            roots = [acb(complex(u))*_two(int(k)) for u, k in zip(z, e)]
                            return HybridRoots(roots, arb(r.normwise), arb(r.envelope),
                                               "scaled C", f"joined {r.blocks} blocks")
        else:
            with ctx.workprec(64):
                return HybridRoots(list(map(acb, map(complex, result.roots))),
                                   arb(result.normwise), arb(result.envelope),
                                   result.method, result.verified_by)
    if deterministic:
        from regularize import solve_deterministic
        result = solve_deterministic(a, bits=bits)
    else:
        result = solve_annular(a, bits=bits, attempts=attempts, seed=seed)
    return HybridRoots(result.roots, result.normwise, result.envelope,
                       "deterministic" if deterministic else "annular", "disjoint disks", result)
