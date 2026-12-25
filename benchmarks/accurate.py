"""Opt-in forward and backward checks on the original binary64 polynomial.

The C solver proposes centers. Reuse high-precision local tables to refine
difficult simple roots. Exact multiplicities may be handled in groups.
A call to the general FLINT isolator is optional and explicitly budgeted.
"""
from collections import defaultdict
from dataclasses import dataclass
import ctypes as ct
import math

from flint import acb, acb_poly, arb, ctx
import numpy as np

from checked_solve import check_coefficients
from exact_factors import square_free_groups
from forward_check import (_certified_radius, _conclude, _floor_dyadic, _jobs, _kernel,
                           _tables, certify_clusters, certify_forward)
from recovery import Library, LIBEXT
from verify_roots import _upper


def _corrections(z, active, solver):
    """Estimate sum z_i/(z_i-z_j) with the same work limits as C EA."""
    mask = np.zeros(len(z), dtype=np.uint8)
    mask[active] = 1
    values = np.empty_like(z)
    f = solver.lib.fast_ea_interactions
    f.argtypes = [ct.c_int, ct.c_void_p, ct.c_void_p, ct.c_void_p]
    f.restype = ct.c_int
    if f(len(z), z.ctypes.data, mask.ctypes.data, values.ctypes.data):
        raise ArithmeticError("multipole interaction budget exhausted")
    with np.errstate(over="ignore", invalid="ignore"):
        sums = z[active]*values[active]
    if not np.all(np.isfinite(sums)):
        raise ArithmeticError("nonfinite interaction")
    return sums


def _prepare(a, z, active, height, modes, direct, kernel):
    result = {}
    for table, group, _, _ in _tables(a, list(map(complex, z[active])), height, modes, direct, kernel):
        for j, *_ in group:
            result[active[j]] = table
    return result


def _seeds(z, tables):
    """Split repeated guesses by balancing the constant and mth Taylor terms."""
    copies = defaultdict(list)
    for i, c in enumerate(z):
        copies[complex(c)].append(i)
    # A fourth power can give two almost identical *pairs* after
    # compression as a square. Try a joint start in such cases.
    bins = {}
    sets = {}
    for c, ids in copies.items():
        if len(ids) < 2:
            continue
        e = math.frexp(max(abs(c.real), abs(c.imag)))[1]
        x = _floor_dyadic(c.real, e-18)
        y = _floor_dyadic(c.imag, e-18)
        near = (bins.get((e, x+dx, y+dy)) for dx in (-1, 0, 1) for dy in (-1, 0, 1))
        target = next((k for k in near if k is not None and len(sets[k])+len(ids) <= 8), c)
        sets.setdefault(target, []).extend(ids)
        bins[e, x, y] = target
    for guess, indices in sets.items():
        m = len(indices)
        c = guess+sum(complex(z[j])-guess for j in indices)/m
        if m > 8:
            raise ArithmeticError("excessive multiplicity among the starting points")
        jet = tables[indices[0]].jet(c)
        v = next(jet)[0].mid()
        for _ in range(m):
            top = next(jet)[0].mid()
        if top.is_zero() or v.is_zero():
            raise ArithmeticError("degenerate starting cluster")
        seed = complex((-v*math.factorial(m)/top).mid())**(1/m)
        if not 0 < abs(seed) < 0.05:
            # An mth derivative can be tiny when even higher powers
            # were compressed. Give the subsequent iteration distinct starts.
            seed = 1e-6*(1+0.25j)
        z[indices] = c*(1+seed*np.exp(2j*np.pi*np.arange(m)/m))


def _reuse(a, z, tables, height, tolerance):
    """Check the final centers using valid cached slices only."""
    jobs, scale = _jobs(a, z, height)
    widest = arb(0)
    for group in jobs.values():
        for j, lo, hi, t, best in group:
            table = tables[j]
            if lo < table.lo or hi > table.hi:
                raise ArithmeticError("new slice needed for certification")
            h = _certified_radius(table, complex(z[j]), t, best, scale, len(z), height, 4)
            widest = max(widest, h)
    return _conclude(z, widest, tolerance)


def _refine(a, roots, *, solver, tolerance, kernel=None, iterations=48, height=160, modes=80,
            direct=96):
    """Refine nonzero starting points, then certify against the original input."""
    a = list(map(complex, a))
    z = np.array(roots, dtype=np.complex128, copy=True, order="C")
    if len(z)+1 != len(a) or not a[0] or not a[-1] or not np.all(np.isfinite(a)):
        raise ValueError("expected a finite polynomial with nonzero endpoints")
    if not np.all(np.isfinite(z)) or np.any(z == 0):
        raise ArithmeticError("invalid starting points")
    active = np.arange(len(z))
    with ctx.workprec(height+64):
        tables = _prepare(a, z, active, height, modes, direct, kernel)
        anchors = z.copy()
        _seeds(z, tables)
        stale = set()
        for it in range(1, iterations+1):
            if it > 1:
                # Move with large changes in radius. Derivatives for
                # certification will use a fresh check of the tilt.
                rebuild = [j for j in active
                           if j in stale or abs(math.log(abs(z[j]))-math.log(abs(anchors[j]))) *
                           (tables[j].hi-tables[j].lo+1) > 4]
                if rebuild:
                    tables.update(_prepare(a, z, rebuild, height, modes, direct, kernel))
                    anchors[rebuild] = z[rebuild]
                    stale.clear()
            sums = _corrections(z, active, solver)
            remaining = []
            for j, approx in zip(active, sums):
                c = complex(z[j])
                table = tables[j]
                try:
                    jet = table.jet(c)
                    v = next(jet)[0].mid()
                except ArithmeticError:
                    # Rebuild in a batch. Repeated single-slice rebuilds
                    # could otherwise spend quadratic work on one sweep.
                    remaining.append(j)
                    stale.add(j)
                    continue
                dv = next(jet)[0].mid()
                den = dv + (table.center-complex(approx))*v
                if den.contains(0):
                    raise ArithmeticError("singular correction")
                step = (v/den).mid()
                # Exact conjugate symmetry can trap a pair approaching
                # distinct real roots, or two real points near a conjugate pair.
                if it in (3, 11, 19) and abs(complex(step)) > 1e-13:
                    step *= 1+0.125j
                new = complex((acb(c)*(1-step)).mid())
                if not new or not (math.isfinite(new.real) and math.isfinite(new.imag)):
                    raise ArithmeticError("unrepresentable correction")
                if new != c and abs(complex(step)) > 3e-16:
                    remaining.append(j)
                z[j] = new
            active = np.asarray(remaining, dtype=int)
            if not len(active):
                break
        try:
            relative = _reuse(a, z, tables, height-32, tolerance)
        except ArithmeticError:
            try:
                relative = certify_clusters(a, z, tolerance=tolerance)
                return z, relative, "cluster", it
            except ArithmeticError:
                relative = certify_forward(a, z, height=height, modes=modes,
                                           direct=direct, tolerance=tolerance).relative
    return z, relative, "refined", it


def isolate_reference(a, max_bits=2048):
    """Slow independent all-root isolation for a square-free factor.

    Bound the relative distance to the isolated roots *after* returning
    to binary64. This is a comparator, outside the fast work bound.
    """
    if max_bits < 128:
        raise ValueError("isolation needs a precision budget of at least 128 bits")
    with ctx.workprec(min(384, max_bits)):
        p = acb_poly(list(map(complex, a)))
        try:
            balls = p.roots(tol=1e-23, maxprec=max_bits)
        except ValueError as exc:
            raise ArithmeticError("FLINT did not isolate the full factor") from exc
        if len(balls) != len(a)-1:
            raise ArithmeticError("missing reference roots")
        z = []
        relative = 0.
        for w in balls:
            c = complex(w.mid())
            if not (w.abs_lower() > 0 and math.isfinite(c.real) and math.isfinite(c.imag)):
                raise ArithmeticError("unresolved or out-of-range reference root")
            relative = max(relative, _upper((w-acb(c)).abs_upper()/w.abs_lower()))
            z.append(c)
        return np.asarray(z, dtype=np.complex128), relative


def _factor(a, solver, tolerance, iterations, reference_bits, accelerated):
    status, z, _, _ = solver.solve(a)
    if not status:
        kernel = _kernel(solver) if accelerated else None
        for attempt in ([kernel, None] if kernel is not None else [None]):
            try:
                bound = certify_forward(a, z, tolerance=tolerance,
                                        library=solver if attempt else None)
                return z, bound.relative, "bounded", 0
            except (ValueError, ArithmeticError) as exc:
                reason = str(exc)
            if iterations > 0:
                try:
                    return _refine(a, z, solver=solver, tolerance=tolerance, kernel=attempt,
                                   iterations=iterations)
                except (ValueError, ArithmeticError) as exc:
                    reason = str(exc)
            try:
                return z, certify_clusters(a, z, tolerance=tolerance), "cluster", 0
            except (ValueError, ArithmeticError):
                pass
    else:
        reason = f"C solver status {status}"
    if reference_bits:
        z, err = isolate_reference(a, reference_bits)
        if err <= tolerance:
            return z, err, "FLINT", 0
        reason = f"rounded reference error bound {err:.4g} exceeds tolerance"
    raise ArithmeticError(f"could not verify forward error for degree {len(a)-1}, {reason}")


@dataclass
class AccurateRoots:
    roots: np.ndarray
    relative: float
    normwise: float
    envelope: float
    groups: list
    verified_by: str


def solve_accurate(a, *, tolerance=1e-10, library=f"build/libpolyroots.{LIBEXT}",
                   iterations=48, reference_bits=0, accelerated=True):
    """Return all roots with three checked bounds, or raise.

    'relative' is for a bijection with roots of the supplied binary64
    polynomial. Zeros at the origin must match exactly. The other two
    bounds are for the reconstructed polynomial with original leading term.
    Try exact multiplicity groups. High multiplicity
    and very ill-conditioned simple roots can defeat this procedure.
    By default, eligible direct slices may use compensated C arithmetic.
    Set accelerated=False to use FLINT balls for all polynomial evaluations.
    Pass reference_bits >= 128 to enable the much slower FLINT fallback.
    """
    a = np.asarray(a, dtype=np.complex128 if np.iscomplexobj(a) else np.float64)
    if a.ndim != 1 or not len(a) or not np.all(np.isfinite(a)) or not a[-1]:
        raise ValueError("expected ascending finite coefficients with nonzero leading term")
    if not (0 < tolerance < 1 and iterations >= 0 and
            (reference_bits == 0 or reference_bits >= 128)):
        raise ValueError("invalid tolerance or solver budget")
    start = int(np.flatnonzero(a)[0])
    if start == len(a)-1:
        return AccurateRoots(np.zeros(start, np.complex128), 0., 0., 0., [], "exact")
    reduced = a[start:]
    try:
        factors = square_free_groups(reduced)
    except ArithmeticError:
        # A bad modular reduction need not mean true multiplicity.
        # Full isolation of the unsplit input would also be a proof.
        factors = [(reduced, 1)]
    solver = library if isinstance(library, Library) else Library(library, bounded=True)
    parts, groups, relative = [np.zeros(start, np.complex128)], [], 0.
    for f, m in factors:
        z, err, method, it = _factor(f, solver, tolerance, iterations, reference_bits, accelerated)
        relative = max(relative, err)
        parts.append(np.repeat(z, m))
        groups.append((len(z), m, method, it))
    roots = np.concatenate(parts)
    nb, eb, via = check_coefficients(a, roots, bits=max(64, math.ceil(-math.log2(tolerance))+12))
    if not max(relative, nb, eb) <= tolerance:
        raise ArithmeticError(f"verification failed, forward={relative:.4g}, N={nb:.4g}, E={eb:.4g}")
    return AccurateRoots(roots, relative, nb, eb, groups, via)
