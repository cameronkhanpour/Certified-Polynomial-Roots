"""Optional certificate for all positive variable scales and top-k sums.

For every R>0 and every k, the sum of the k largest magnitudes among
(a_hat[j]-a[j])*R**j is at most uniform times the sum of the k largest
magnitudes among a[j]*R**j. This controls all symmetric norms, including
the coefficient 1-, 2- and infinity-norms.
"""
import ctypes as ct
from dataclasses import dataclass, replace
from functools import lru_cache
import math

import numpy as np

from dyadic_solver import _ANGULAR_LIMIT, _NATIVE_LIMIT, _solver, solve_accelerated, verify_accelerated
from five_stage import FiveStageResult
from recovery import LIBEXT


@dataclass(slots=True)
class UniformResult(FiveStageResult):
    uniform: float = math.inf
    factor: int | None = None
    proof: str = "envelope"


@dataclass(slots=True, frozen=True)
class UniformCheck:
    verified: bool
    uniform: float
    factor: int | None
    audit: object
    proof: str = "envelope"


def _input(a, tolerance):
    c = np.ascontiguousarray(a, dtype=np.complex128 if np.iscomplexobj(a) else np.float64)
    tol = float(tolerance)
    if (c.ndim != 1 or not len(c) or not c[-1] or not np.all(np.isfinite(c))
            or not 0 < tol < 1):
        raise ValueError("expected finite binary64 coefficients with nonzero leading "
                         "term and a tolerance in (0,1)")
    return c, tol


def _upper(value, k):
    """Ceiling of k*value in binary64, including gradual underflow."""
    p = value*k
    if not math.isfinite(p):
        return math.inf
    x, y = value.as_integer_ratio()
    r, s = p.as_integer_ratio()
    return math.nextafter(p, math.inf) if r*y < x*k*s else p


def _lower(value, k):
    """Floor of value/k in binary64. This can be zero."""
    q = value/k
    x, y = value.as_integer_ratio()
    r, s = q.as_integer_ratio()
    return math.nextafter(q, 0.) if r*k*y > x*s else q


@lru_cache(maxsize=1)
def _density_kernel():
    try:
        fn = ct.CDLL(f"build/solver_uniform.{LIBEXT}").polyroots_uniform_factor
    except (OSError, AttributeError):
        return None
    fn.argtypes = [ct.c_int, ct.c_void_p]
    fn.restype = ct.c_int
    return fn


def _hull_factor(a):
    """Upper bound on the transfer from the concave envelope to top-k sums.

    Strip origin factors. E forces exact zero error there and the leading
    coefficient is fixed. This gives a factor of n even without a hull.
    """
    offset = int(np.argmax(a != 0))
    n = len(a)-1-offset
    best = max(1, n)
    if n <= 2 or n > _NATIVE_LIMIT:
        return best
    c = np.ascontiguousarray(a[offset:], dtype=np.complex128)
    density = _density_kernel()
    if density is not None:
        answer = density(n, c.ctypes.data)
        if answer:
            best = min(best, answer)
    if best <= 6:
        return best
    hull = getattr(_solver().verifier.dll, "polyroots_hull_floors", None)
    if hull is None:
        return best
    floors = np.empty(n+1, dtype=np.intc)
    hull.argtypes = [ct.c_int, ct.c_void_p, ct.c_void_p]
    hull.restype = ct.c_int
    if not hull(n, c.ctypes.data, floors.ctypes.data):
        return best
    peak = np.maximum(np.abs(c.real), np.abs(c.imag))
    # floor(H) minus floor(log2(peak)), exact even for subnormals.
    debt = floors + 1 - np.frexp(peak)[1]
    debt[peak == 0.] = 4096
    w = 0
    while (6 << w) < best:
        # Every hull vertex is an anchor for all w. Interpolate between
        # consecutive anchors. The largest column sum is half of width.
        anchors = np.flatnonzero(debt <= w)
        width = max(int(anchors[1])+1, n-int(anchors[-2])+1)
        if len(anchors) > 2:
            width = max(width, int((anchors[2:]-anchors[:-2]).max()))
        best = min(best, (3 << w)*width)
        w += 1
    return best


def transfer_factor(a):
    """Return K such that K times a certified E suffices for all top-k sums."""
    return _hull_factor(_input(a, .5)[0])


def _extend(r, factor, bound):
    return UniformResult(r.roots, r.normwise, r.envelope, r.method, r.detail,
                         r.report, r.native_status, r.exponents, r.relative,
                         bound, factor)


def _reuse(c, r, tol, k):
    """Try a sharper proof or a single compensated update of this list."""
    if (r.exponents is not None or r.detail in ("arcs","exponents")) and len(c)<=8193:
        from uniform_rows import row_certificate
        proof = row_certificate(c,r.roots,exponents=r.exponents)
        if proof is not None and proof.bound <= tol:
            return replace(_extend(r,None,proof.bound),proof="rows")
    if (r.exponents is not None or not c[0] or not isinstance(r.roots,np.ndarray)
            or r.roots.dtype != np.complex128 or not 256 <= len(r.roots) <= _NATIVE_LIMIT):
        return None
    v = _solver().verifier
    target = _lower(tol,k)
    if r.detail in ("polygon","rings","orbit","powers"):
        # The specialized analytic bounds are sometimes loose. Check
        # N at the original tolerance, and require the sharper E alone.
        try:
            nb, eb, via = v.arcs(c,r.roots,tol)
        except ArithmeticError:
            return None
    elif r.detail=="arcs" and len(r.roots)>=4096 and k<=64:
        try:
            nb, eb, via = v.check(c,r.roots,target)
        except ArithmeticError:
            return None
        if not (nb <= target and eb <= target):
            return None
    else:
        if len(r.roots)>_ANGULAR_LIMIT or target<2.**-84:
            return None
        from dyadic_refine import split
        s = split(v,c,r.roots,target,r.report,native_status=r.native_status)
        if s is None or _upper(s.envelope,k)>tol:
            return None
        return _extend(s,k,_upper(s.envelope,k))
    bound = _upper(eb,k)
    if nb <= tol and bound <= tol:
        fresh = replace(r, normwise=min(r.normwise,nb), envelope=eb,
                        detail=r.detail+"-rechecked-"+via)
        return _extend(fresh,k,bound)
    return None


def solve_uniform(a, tolerance=1.e-10):
    """Solve under the all-scales guarantee. Preserve the root representation."""
    c, tol = _input(a, tolerance)
    n = len(c)-1
    if n <= _NATIVE_LIMIT:
        # First try the unmodified result at ordinary accuracy. Often
        # even the crude factor works, so avoid building another hull.
        if tol >= 1.e-11:
            r = solve_accelerated(c, tol)
            k = max(1, n)
            bound = _upper(r.envelope, k)
            if bound <= tol:
                return _extend(r, k, bound)
            k = _hull_factor(c)
            bound = _upper(r.envelope, k)
            if bound <= tol:
                return _extend(r, k, bound)
            improved = _reuse(c,r,tol,k)
            if improved is not None:
                return improved
        else:
            k = _hull_factor(c)
        target = _lower(tol, k)
        if target:
            r = solve_accelerated(c, target)
            bound = _upper(r.envelope, k)
            if bound <= tol:
                return _extend(r, k, bound)

    # No underflowing target, heuristic multipliers or missing digit
    # margin in this branch. Use the stronger rootwise transfer directly.
    from dyadic_restart import solve_integer
    result = solve_integer(c, 1-math.frexp(tol)[1], disks=False, cover=False)
    return UniformResult(result.roots, result.bound, result.bound, "local",
                         result.method, result.stats, uniform=result.bound, proof="relative")


def verify_uniform(a, roots, tolerance=1.e-10, *, exponents=None, low=None):
    """Sufficient test. False means inconclusive for the all-scales property.

    The inference uses coefficient upper bounds. A list proved by
    direct relative-root transfer can pass the specification even if this
    independent test lacks the precision or the slack to accept it.
    """
    c, tol = _input(a, tolerance)
    k = _hull_factor(c)
    target = _lower(tol, k) or math.ulp(0.)
    check = verify_accelerated(c, roots, tol, exponents=exponents, low=low)
    bound = _upper(check.envelope, k) if check.verified else math.inf
    if bound <= tol:
        return UniformCheck(True, bound, k, check)
    if low is None and c[0]:
        from uniform_rows import binary_array, row_certificate
        from dyadic_audit import Audit
        if exponents is None and 256 <= len(c)-1 <= _NATIVE_LIMIT and binary_array(roots,len(c)-1):
            # The ordinary test may have stopped at a polygon estimate,
            # or N may exceed tol/K even when E meets that threshold.
            try:
                nb,eb,via = _solver().verifier.arcs(c,roots,tol)
            except ArithmeticError:
                pass
            else:
                improved = _upper(eb,k)
                if nb<=tol and improved<=tol:
                    audit = Audit(True,nb,eb,0,0,1,"direct-"+via)
                    return UniformCheck(True,improved,k,audit)
        row = row_certificate(c,roots,exponents=exponents)
        if row is not None and row.bound<=tol:
            audit = Audit(True,row.bound,row.bound,0,0,1,"wide-rows")
            return UniformCheck(True,row.bound,None,audit,"rows")
    if target < tol:
        tighter = verify_accelerated(c, roots, target, exponents=exponents, low=low)
        if tighter.verified:
            check, bound = tighter, _upper(tighter.envelope,k)
    return UniformCheck(bound <= tol, bound, k, check)
