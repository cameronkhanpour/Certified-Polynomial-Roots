"""Deterministic recovery on the original input after a native decline.

The final route uses bounded local subdivision in both chart types.

"""
from dataclasses import dataclass
import math

from flint import acb, acb_poly, arb, ctx
import numpy as np

from annular import _Centers, _model_budget, _propose, _two, budget
from chart_cover import cover, heights
from finite_charts import SearchStats, search, _modular_choice, _newton_disks
from perturbation import grouped_support
from verify_roots import _interleave


@dataclass(slots=True)
class Recovery:
    roots: list
    bound: float
    method: str
    stats: SearchStats


def _finish(roots, offset, n, bits, eta, delta, method, stats):
    """Round the combined endpoint and root perturbation bound outward."""
    if len(roots) != n or any(z.is_zero() or not z.is_exact() or
                             not z.is_finite() for z in roots):
        raise ArithmeticError("expected one finite dyadic center per nonzero root")
    bound = ((1+eta)*(1+n*delta)**n-1).upper()
    if not bound <= _two(-bits):
        raise ArithmeticError("insufficient recovery accuracy")
    # Reporting the target itself avoids downward rounding at subnormal bounds.
    return Recovery([acb(0)]*offset + roots, math.ldexp(1., -bits), method, stats)


def _preset(a, groups, eta):
    q = list(map(acb, a))
    for group, shift in zip(groups, (-eta, eta/2)):
        for k in group:
            q[k] *= 1+shift
    if any(not z.is_exact() for z in q):
        raise ArithmeticError("inexact preset")
    return q


def _single(q, delta, precision):
    """Fixed small degree only. Require all simple, isolated FLINT balls."""
    if len(q) == 2:
        balls = [-q[0]/q[1]]
    else:
        try:
            balls = acb_poly(q).roots(tol=delta/4, maxprec=precision)
        except ValueError:
            return None
    if len(balls) != len(q)-1 or any(not z.rad() <= delta*z.abs_lower()
                                    or z.contains(0) for z in balls):
        return None
    return [z.mid() for z in balls]


def _split(a, offset, bits, guesses, corrections, stats, *, allow_unmoved=False):
    """Try a batched Newton step and check the *unrounded* sum globally.

    A single exceptionally small root gets the linear approximation at
    zero. We can reuse a regular seed in its C slot because the Newton
    proposals are independent. Only the subsequent ball product matters.
    """
    n = len(a)-1
    z = guesses[guesses != 0]
    if len(z) != n:
        return None
    tiny = np.flatnonzero(np.abs(z) < 2.**-970)
    if len(tiny):
        if len(tiny) != 1 or not a[1] or n == 1:
            return None
        z[tiny[0]] = z[0 if tiny[0] else 1]
    stats.trials += 1
    step = corrections(a, z)
    if step is None and not allow_unmoved:
        return None
    with ctx.workprec(bits + 3*n.bit_length() + 96):
        if step is None:
            roots = [acb(complex(x)) for x in z]
        else:
            roots = [(acb(complex(x))-acb(complex(y))).mid() for x, y in zip(z, step)]
        if len(tiny):
            roots[tiny[0]] = (-acb(a[0])/acb(a[1])).mid()
        if any(not v.is_finite() or v.is_zero() for v in roots):
            return None
        order = _interleave(np.argsort(np.angle(z)))
        p = acb_poly(a)
        diff = acb_poly.from_roots([roots[i] for i in order])*p[n]-p
        target = _two(-bits)
        # The upper log envelope dominates the chord between any two
        # nonzero endpoints. For k>=1 take the better of the endpoint
        # minima for [0,n] and [1,n]. A uniform coefficient bound using
        # the largest input component also controls the relative 2-norm.
        c0, c1, cn = (p[k].abs_lower() for k in (0, 1, n))
        floor = min(max(c0, c1), cn)
        peak = max(p[k].abs_lower() for k in range(n+1))
        uniform = (peak/arb(n+1).sqrt()).lower()
        limit = target*min(floor, uniform)
        if not diff[0].abs_upper() <= target*min(c0, uniform):
            return None
        if any(not diff[k].abs_upper() <= limit for k in range(1, n+1)):
            return None
        return Recovery([acb(0)]*offset+roots, math.ldexp(1., -bits), "split", stats)


def _assign(guesses, n, bands):
    """Map each nonzero guess to at most one chart for local refinement.

    No count depends on the mapping, the binary64 logs or the guesses.
    """
    ordered = np.sort(guesses[guesses != 0], kind="stable")
    if len(ordered) != n or np.any(ordered[:-1] == ordered[1:]):
        return None  # Equal guesses would iterate to the same center.
    lookup = {(b.scale, b.index): b for b in bands}
    scales = sorted({b.scale for b in bands})
    seeds = {}
    count = 0
    for v in guesses:
        z = complex(v)
        if not z:
            continue
        size = abs(z)
        if not math.isfinite(size):
            return None
        x = math.log2(size)
        for s in scales:
            i = round(x*s)
            b = lookup.get((s, i))
            if b is not None:
                angle = math.atan2(z.imag, z.real)*s
                k = round(-2*angle/math.pi)
                u = complex((s*x-i)*math.log(2), angle+k*math.pi/2)
                charts = seeds.setdefault(b, {})
                charts.setdefault(k % (4*s), []).append(u)
                count += 1
                break
    return seeds if count == n else None


def _scout(q, y, bands, work, stats, seeds=None):
    """Only the bounded proposal pass. No recursive subdivision."""
    centers = _Centers(work.m)
    for z in _propose(q, y, bands, work, stats, True, seeds=seeds):
        if centers.insert(z):
            stats.accepted += 1
            if len(centers.roots) == len(q)-1:
                return centers.roots
        else:
            stats.duplicates += 1
    return None


def _early(a, offset, groups, bits, stats, guesses):
    n = len(a)-1
    span = 16 if n >= 384 else 8
    if n > 8192:
        span = max(span, 1 << ((128+bits+n.bit_length()-1).bit_length()-4))
    full = budget(n, bits, span=span, support="two")
    y = heights(a)
    exps = [x for x in y if x is not None]
    if n <= 2 or (n <= 128 and max(exps)-min(exps) <= 384):
        with ctx.workprec(full.precision):
            delta = _two(-bits-2*n.bit_length()-5)
            for eta in (arb(0), _two(-bits-2)):
                stats.trials += 1
                z = _single(_preset(a, groups, eta), delta, full.precision)
                if z is not None:
                    method = "single" if eta.is_zero() else "single-preset"
                    return _finish(z, offset, n, bits, eta, delta, method, stats)
        if n <= 2:
            return None

    # Shorter Taylor expansions for polishing. Even when the seeds are
    # inaccurate every retained disk must pass the same chart inequality.
    if guesses is not None:
        m = bits + 2*n.bit_length() + 8
        short = _model_budget(n.bit_length(), span, m, m+48, full.curvature)
        for work in (short, full):
            bands = cover(y, work.height, span)
            seeds = _assign(guesses, n, bands)
            if seeds is None:
                break
            stats.trials += 1
            stats.bands += len(seeds)
            stats.charts += sum(len(d) for d in seeds.values())
            with ctx.workprec(work.precision):
                z = _scout(list(map(acb, a)), y, bands, work, stats, seeds)
                if z is not None:
                    return _finish(z, offset, n, bits, arb(0), _two(3-work.m),
                                   "seeded", stats)

    # Restart from the coefficients alone, including when no native list
    # exists. The bounded scouts are optional, the selector follows a miss.
    bands = cover(y, full.height, span)
    stats.bands += len(bands)
    stats.charts += sum(4*b.scale for b in bands)
    with ctx.workprec(full.precision):
        for eta in (arb(0), _two(-bits-2)):
            stats.trials += 1
            q = _preset(a, groups, eta)
            z = _scout(q, y, bands, full, stats)
            if z is not None:
                method = "charts" if eta.is_zero() else "charts-preset"
                return _finish(z, offset, n, bits, eta, _two(3-full.m), method, stats)
    return None


def _modular(a, bits, stats, guesses, propose, corrections):
    """Try an exactly square-free, constant-term perturbation first.

    GCD success says nothing about floating-point conditioning. Require
    all n root disks as well. Otherwise return to the general algorithm.
    """
    n = len(a)-1
    work = budget(n, bits, span=8, support="two")
    with ctx.workprec(work.precision):
        # For sub-ulp displacements the rounded coefficient often equals
        # the input. Reserve margin for the uniform norm test on that term.
        choice_bits = bits + n.bit_length()//2+2 if n > 128 and bits >= 52 else bits
        q = _modular_choice(a, choice_bits, stats)
        if q is None:
            return None
        stats.trials += 1
        if n <= 128:
            output = _newton_disks(q, bits)
            if output is None:
                exponent = -bits-2*n.bit_length()-5
                roots = _single(q, _two(exponent), work.precision)
                if roots is None:
                    shifted = _newton_disks(q, bits, translate=True)
                    if shifted is None:
                        return None
                    roots, exponent = shifted
                    stats.selector = "modular-shift"
                else:
                    stats.selector = "modular-balls"
            else:
                roots, exponent = output
                stats.selector = "modular"
            stats.accepted += n
        else:
            if propose is not None:
                rounded = [complex(z) for z in q]
                hint = propose(rounded)
                if hint is not None:
                    guesses = hint
                    if bits <= 82 and corrections is not None:
                        # The C computation uses rounded q, but the product
                        # must pass against exact q. Both coefficient errors
                        # compose via (1+eta)^2-1, eta = 2^(-bits-2).
                        candidate = _split(q, 0, bits+2, hint, corrections, stats,
                                           allow_unmoved=True)
                        if candidate is not None:
                            stats.selector = "modular-product"
                            stats.models_bits = bits+2+3*n.bit_length()+96
                            return candidate.roots, None, work.precision
            y = heights(a)
            bands = cover(y, work.height, work.span)
            seeds = None if guesses is None else _assign(guesses, n, bands)
            stats.bands += len(bands)
            stats.charts += sum(4*b.scale for b in bands)
            roots = _scout(q, y, bands, work, stats, seeds)
            if roots is None and seeds is not None:
                roots = _scout(q, y, bands, work, stats)
            if roots is None:
                return None
            stats.selector = "modular-charts"
            exponent = 3-work.m
        stats.models_bits = work.precision
        return roots, exponent, work.precision


def recover(a, bits=34, *, guesses=None, corrections=None, propose=None, force_selection=False,
            force_general=False, span=None, shortcuts_only=False):
    """Solve from the original binary64 coefficients. No random choices.

    force_selection includes the modular selector. force_general runs the
    general chart construction even on tiny inputs. With shortcuts_only
    return None when a different terminal solver should take over.
    """
    a = list(map(complex, a))
    if not a or not a[-1] or any(not math.isfinite(x) for z in a for x in (z.real, z.imag)):
        raise ValueError("expected finite coefficients with a nonzero leading term")
    if not isinstance(bits, int) or not 1 <= bits <= 1074:
        raise ValueError("expected between 1 and 1074 target bits")
    offset = next(k for k, z in enumerate(a) if z)
    a = a[offset:]
    stats = SearchStats()
    force_selection = force_selection or force_general
    if len(a) == 1:
        return Recovery([acb(0)]*offset, 0., "monomial", stats)
    # Cap the optional whole-list Arb product and hash-based seed lookup.
    # Larger restarts use the independent bounded chart passes.
    if len(a)-1 > 8192:
        guesses = None
    if not force_selection and corrections is not None and guesses is not None and bits <= 84:
        candidate = _split(a, offset, bits, guesses, corrections, stats)
        if candidate is not None:
            return candidate
    groups = grouped_support(a, "two")
    if not force_selection:
        try:
            early = _early(a, offset, groups, bits, stats, guesses)
        except ArithmeticError:
            early = None
        if early is not None:
            return early
    result = None
    if not force_general and span is None:
        try:
            result = _modular(a, bits, stats, guesses, propose, corrections)
        except ArithmeticError:
            result = None
    if result is None:
        if shortcuts_only:
            return None
        result = search(a, bits, groups, stats, span)
    roots, exponent, precision = result
    with ctx.workprec(precision):
        if exponent is None:
            if not (1+_two(-bits-2))**2-1 <= _two(-bits):
                raise ArithmeticError("insufficient coefficient budget")
            return Recovery([acb(0)]*offset+roots, math.ldexp(1., -bits), "selected", stats)
        return _finish(roots, offset, len(a)-1, bits, _two(-bits-2),
                       _two(exponent), "selected", stats)
