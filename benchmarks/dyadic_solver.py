"""Fast whole-list verification and deterministic dyadic restart.

Use ascending finite binary64 coefficients. Keep the returned precision
and, when present, the separate exponent array.
"""
import ctypes as ct
from contextvars import ContextVar
from functools import lru_cache
import math

import numpy as np

from five_stage import FiveStageResult, FiveStageSolver
from packed_check import Bounds, CheckedFailure, PackedVerifier
from recovery import LIBEXT, Report


# The verifier is shared. Request the extra proof only in the calling
# solver context, and keep the proof on the report for this solve.
_request_adjacent = ContextVar("request_adjacent", default=False)


class DyadicVerifier(PackedVerifier):
    """Native solver and standalone candidate checker. Both may decline."""

    _scaled_symbol = "polyroots_solve_scaled_accelerated"

    def __init__(self, path=f"build/libpolyroots_check.{LIBEXT}"):
        super().__init__(path)
        check = self.dll.polyroots_check_candidate_accelerated
        check.argtypes = self.automatic.argtypes
        check.restype = ct.c_int
        self.automatic = check
        self.scaled_check = getattr(self.dll, "polyroots_check_scaled_accelerated", None)
        if self.scaled_check is not None:
            self.scaled_check.argtypes = (check.argtypes[:3] + [ct.c_void_p]
                                          + check.argtypes[3:])
            self.scaled_check.restype = ct.c_int
        self._adjacent = {}
        for tag in self.solvers:
            fn = getattr(self.dll, f"polyroots_solve_{tag}_accelerated")
            fn.argtypes = check.argtypes + [ct.POINTER(Report)]
            fn.restype = ct.c_int
            self.solvers[tag] = fn
            extra = getattr(self.dll, f"polyroots_solve_{tag}_adjacent", None)
            if extra is not None:
                extra.argtypes = fn.argtypes + [ct.POINTER(ct.c_double)]
                extra.restype = ct.c_int
                self._adjacent[tag] = extra

    def _native_solve(self, tag, n, a, z, tolerance, bounds, report):
        if _request_adjacent.get() and tag in self._adjacent:
            bound = ct.c_double(math.inf)
            status = self._adjacent[tag](n, a.ctypes.data, z.ctypes.data, tolerance,
                                         ct.byref(bounds), ct.byref(report), ct.byref(bound))
            if status == 0 and bounds.first_bits > 0:
                report.adjacent = bound.value
            return status
        return super()._native_solve(tag, n, a, z, tolerance, bounds, report)

    def split(self, a, tolerance=1.e-10):
        """Try one native two-limb solve and return hi, lo, bounds.

        Each point is the exact sum hi[j]+lo[j]. Adding the arrays in
        binary64 can invalidate the bounds. Require nonzero endpoints
        and degree 1 through 2**22. Raise CheckedFailure on a decline.
        """
        c = np.ascontiguousarray(a, dtype=np.complex128)
        n = len(c) - 1
        if (c.ndim != 1 or not 1 <= n <= _NATIVE_LIMIT or not 0 < tolerance < 1
                or not c[0] or not c[-1] or not np.all(np.isfinite(c))):
            raise ValueError("expected finite coefficients, nonzero endpoints, "
                             "degree 1 through 2**22 and tolerance in (0,1)")
        fn = getattr(self.dll, "polyroots_solve_split_accelerated", None)
        if fn is None:
            raise CheckedFailure(-3)
        hi, lo = np.empty(n, complex), np.empty(n, complex)
        b = Bounds()
        fn.argtypes = [ct.c_int, ct.c_void_p, ct.c_void_p, ct.c_void_p,
                       ct.c_double, ct.POINTER(Bounds)]
        fn.restype = ct.c_int
        rc = fn(n, c.ctypes.data, hi.ctypes.data, lo.ctypes.data, tolerance, ct.byref(b))
        if rc:
            raise CheckedFailure(rc)
        return hi, lo, b

    def _certify_split(self, a, hi, lo, tol):
        from dyadic_audit import Audit, verify_dyadic
        from dyadic_refine import exact_sums
        c = np.ascontiguousarray(a, dtype=np.complex128)
        n = len(c)-1
        # Do not silently lose sub-ulp changes in an integer, extended
        # precision array, object array or mixed Python sequence.
        for v in (hi, lo):
            if (type(v) is not np.ndarray or v.dtype not in
                    (np.float16, np.float32, np.float64, np.complex64, np.complex128)
                    or v.shape != (n,) or not np.all(np.isfinite(v))):
                raise ValueError("expected two complete binary floating-point arrays "
                                 "of at most 64 bits per real component")
        if (c.ndim != 1 or n < 0 or not c[-1] or not np.all(np.isfinite(c))
                or not 0 < tol < 1):
            raise ValueError("expected valid coefficients and tolerance in (0,1)")
        x = np.ascontiguousarray(hi, dtype=np.complex128)
        y = np.ascontiguousarray(lo, dtype=np.complex128)
        if 1 <= n <= _NATIVE_LIMIT and c[0]:
            check = self.dll.polyroots_check_split_accelerated
            check.argtypes = [ct.c_int, ct.c_void_p, ct.c_void_p, ct.c_void_p,
                              ct.c_double, ct.POINTER(Bounds)]
            check.restype = ct.c_int
            b = Bounds()
            rc = check(n, c.ctypes.data, x.ctypes.data, y.ctypes.data, tol, ct.byref(b))
            if not rc or (rc == -6 and b.first_bits in (-2, -10, -11)):
                return Audit(rc == 0, b.normwise, b.envelope, 0, 0, 1, "split-"+b.label)
        return verify_dyadic(c, exact_sums(x,y), tol)

    def _check_scaled(self, a, z, e, tol):
        """Keep the external exponent exact, including during sorting."""
        if self.scaled_check is None or len(z) > 32768:
            return None
        if type(e) not in (np.ndarray, tuple, list):
            return None
        sh = np.asarray(e)
        if (sh.dtype.kind not in "iu" or sh.shape != (len(z),) or not len(z)
                or int(sh.min()) < -(1<<31) or int(sh.max()) >= 1<<31):
            return None
        c = np.ascontiguousarray(a, dtype=np.complex128)
        if c.ndim != 1 or z.shape != (len(c)-1,):
            raise ValueError("expected a coefficient vector and full list")
        if not c[0]:
            # Discard only exact origin factors. The integer reader
            # handles wrong counts, invalid data and pure monomials.
            if not c[-1] or not np.all(np.isfinite(c)):
                return None
            start = int(np.argmax(c != 0))
            keep = z != 0
            if start == len(z) or len(z)-start != np.count_nonzero(keep):
                return None
            c, z, sh = c[start:], z[keep], sh[keep]
        z = np.ascontiguousarray(z, dtype=np.complex128)
        sh = np.ascontiguousarray(sh, dtype=np.intc)
        b = Bounds()
        rc = self.scaled_check(len(z), c.ctypes.data, z.ctypes.data,
                               sh.ctypes.data, tol, ct.byref(b))
        if rc in (0, -6) and b.first_bits == -9:
            from dyadic_audit import Audit
            return Audit(rc == 0, b.normwise, b.envelope, 0, 0, 1, "native-scaled")
        return None

    def certify(self, a, roots, tolerance=1.e-10, *, exponents=None, low=None):
        """Check the supplied list with a guaranteed one-percent margin.

        A positive result certifies both global errors within tolerance.
        A negative result excludes both being <= 0.99*tolerance. Never
        rounds a supplied exact or extended-range point to binary64.
        """
        from dyadic_audit import Audit, verify_dyadic
        n = len(a)-1
        tol = float(tolerance)
        if low is not None:
            if exponents is not None:
                raise ValueError("supply only one of low and exponents")
            return self._certify_split(a,roots,low,tol)
        if exponents is None and type(roots) in (list,tuple):
            from dyadic_points import certify_points
            proof = certify_points(self,a,roots,tol)
            if proof is not None:
                return proof
        # Even an apparently harmless conversion of a mixed Python list
        # can lose the low bit that changes the test. Only bypass the
        # exact reader for an explicitly supported storage type.
        native = (1 <= n <= _NATIVE_LIMIT and type(roots) is np.ndarray
                  and roots.dtype in (np.float16, np.float32, np.float64,
                                      np.complex64, np.complex128))
        if native and exponents is not None:
            proof = self._check_scaled(a, roots, exponents, tol)
            if proof is not None:
                return proof
        if native and exponents is None:
            try:
                nb, eb, label = self.check(a,roots,tol)
            except ArithmeticError:
                pass
            else:
                if nb <= tol and eb <= tol:
                    return Audit(True,nb,eb,0,0,1,"native-"+label)
                # These backends return a finite miss only after
                # proving a lower bound. A packed upper bound alone is
                # insufficient evidence for a negative decision.
                if label in ("arcs","powers","samples","exponents","band"):
                    return Audit(False,nb,eb,0,0,1,"native-"+label)
        return verify_dyadic(a,roots,tol,exponents=exponents)

    def samples(self, a, roots, tolerance=1.e-10):
        """Certify N and E via hierarchical sampling only.

        No sorting, refinement, product tree or retries. Return both
        upper bounds and the label on success, raise CheckedFailure
        on an inconclusive or failed check. Strip exact origins first.
        """
        return self._standalone("samples", a, roots, tolerance)

    def band(self, a, roots, tolerance=1.e-10):
        """Apply only the midpoint Fourier verifier, including sorting.

        Strip exact origins first. Degrees 256 through 2**22. Raise
        CheckedFailure on a miss or an inconclusive enclosure.
        """
        return self._standalone("band", a, roots, tolerance)

    def arcs(self, a, roots, tolerance=1.e-10):
        """Ordinary Fourier tree, same sorting as band(), no retries."""
        return self._standalone("arcs", a, roots, tolerance)

    def _standalone(self, method, a, roots, tolerance):
        c = np.ascontiguousarray(a,dtype=complex)
        z = np.ascontiguousarray(roots,dtype=complex)
        if (c.ndim != 1 or not 2 <= len(c) < 2**31 or not c[0] or not c[-1]
                or z.shape != (len(c)-1,) or not 0 < tolerance < 1
                or not np.all(np.isfinite(c)) or not np.all(np.isfinite(z))):
            raise ValueError("expected nonzero endpoints, a complete finite list "
                             "and tolerance in (0,1)")
        check = getattr(self.dll, f"polyroots_check_{method}_accelerated")
        check.argtypes = self.automatic.argtypes
        check.restype = ct.c_int
        b = Bounds()
        status = check(len(z),c.ctypes.data,z.ctypes.data,tolerance,ct.byref(b))
        if status:
            raise CheckedFailure(status)
        return b.normwise,b.envelope,b.label

    def ring(self, a, tolerance=1.e-10):
        """Try a power of a binomial. A finite relative field also
        certifies a matching with multiplicity for the exact input.
        """
        c = np.ascontiguousarray(a,dtype=complex)
        if (c.ndim != 1 or not 3 <= len(c) < 2**31 or not c[0] or not c[-1]
                or not 0 < tolerance < 1 or not np.all(np.isfinite(c))):
            raise ValueError("expected positive tolerance below one, finite coefficients, "
                             "degree at least two and nonzero endpoints")
        fn = self.dll.polyroots_solve_ring_accelerated
        fn.argtypes = self.automatic.argtypes + [ct.POINTER(ct.c_double)]
        fn.restype = ct.c_int
        z = np.empty(len(c)-1,dtype=complex)
        b, r = Bounds(), ct.c_double()
        status = fn(len(z),c.ctypes.data,z.ctypes.data,tolerance,ct.byref(b),ct.byref(r))
        if status:
            raise CheckedFailure(status)
        return FiveStageResult(z,b.normwise,b.envelope,"accelerated",b.label,None,
                               relative=r.value if math.isfinite(r.value) else None)

    def match(self, a, roots, *, tolerance=1.e-10, target=1.e-10):
        """Check an existing binary64 list without moving any points.

        Require a relative bijection to the original roots as well as
        both global coefficient bounds. May decline if disks overlap or
        the fixed work budget is insufficient. Strip exact origins first.
        """
        c = np.ascontiguousarray(a,dtype=complex)
        z = np.ascontiguousarray(roots,dtype=complex)
        if (c.ndim != 1 or not 9 <= len(c) <= (1<<20)+1 or not c[0] or not c[-1]
                or z.shape != (len(c)-1,) or not 0 < tolerance < 1
                or not 2.**-44 <= target <= 2.**-26
                or not np.all(np.isfinite(c)) or not np.all(np.isfinite(z))):
            raise ValueError("expected nonzero endpoints, degree 8 to 1048576, a complete "
                             "finite list, tolerance in (0,1), target in [2^-44,2^-26]")
        check = self.dll.polyroots_match_accelerated
        check.argtypes = [ct.c_int,ct.c_void_p,ct.c_void_p,ct.c_double,ct.c_double,
                          ct.POINTER(Bounds)]
        check.restype = ct.c_int
        b = Bounds()
        status = check(len(z),c.ctypes.data,z.ctypes.data,tolerance,target,ct.byref(b))
        if status:
            raise CheckedFailure(status)
        return FiveStageResult(z,b.normwise,b.envelope,"accelerated","matched-"+b.label,
                               None,relative=target)

    def polish(self, a, start=None, *, tolerance=1.e-10, target=1.e-10):
        """Require a bijection to the original roots as well as N and E.

        Limited to degree 1024 with nonzero endpoints. May decline. Pass
        start=None for deterministic seeds from the coefficient polygon.
        """
        c = np.ascontiguousarray(a,dtype=complex)
        if (c.ndim != 1 or not 2 <= len(c) <= 1025 or not 0 < tolerance < 1
                or not 0 < target <= 1.e-6 or not np.all(np.isfinite(c))
                or not c[0] or not c[-1]):
            raise ValueError("expected finite coefficients with nonzero endpoints, "
                             "degree 1 to 1024, tolerance in (0,1), target in (0,1e-6]")
        z = np.empty(len(c)-1,dtype=complex)
        if start is not None:
            start = np.ascontiguousarray(start,dtype=complex)
            if start.shape != z.shape or not np.all(np.isfinite(start)):
                raise ValueError("one finite starting point per root required")
        fn = self.dll.polyroots_polish_accelerated
        fn.argtypes = ([ct.c_int]+[ct.c_void_p]*3+[ct.c_double]*2+
                       [ct.POINTER(Bounds),ct.POINTER(ct.c_double)])
        fn.restype = ct.c_int
        b, r = Bounds(), ct.c_double()
        rc = fn(len(z),c.ctypes.data,None if start is None else start.ctypes.data,
                z.ctypes.data,tolerance,target,ct.byref(b),ct.byref(r))
        if rc:
            raise CheckedFailure(rc)
        return FiveStageResult(z,b.normwise,b.envelope,"accelerated","located-"+b.label,
                               None,relative=r.value)


# The native library has finite index and digit limits. The caps here
# also isolate the asymptotic restart from any large library product or
# floating-point isolation routine with an unspecified work schedule.
_NATIVE_LIMIT = 1 << 22
_ANGULAR_LIMIT = 1 << 20
_SHORTCUT_LIMIT = 8192


def _normalized(a):
    """Try an exact common power of two on an extreme coefficient vector.

    N and E are homogeneous of degree zero and a common multiplier leaves
    all roots unchanged. A retry normalizes the largest component into
    [1/2,1), so a second application to that input always returns None.
    """
    values = np.ascontiguousarray(a, dtype=complex if np.iscomplexobj(a) else float)
    parts = values.view(np.float64)
    peak = float(np.max(np.abs(parts)))
    if not (0. < peak < math.inf):
        return None
    e = math.frexp(peak)[1]
    if -950 <= e <= 950:
        return None
    with np.errstate(under="ignore",over="ignore",invalid="ignore"):
        scaled = np.ldexp(parts,-e)
        restored = np.ldexp(scaled,e)
    # Scaling up to the finite normal range is exact. If the downshift
    # came first, the reverse upshift is exact, so equality is necessary
    # and sufficient. Include signed zeros in the comparison.
    if not np.array_equal(restored.view(np.uint64),parts.view(np.uint64)):
        return None
    return scaled.view(values.dtype)


def _tiny(x, neighbor):
    """Cheap routing hint. Any returned factor still has to verify.

    A non-tiny endpoint can also give a subnormal root if the adjacent
    coefficient is huge. Multiplication by 2^-1000 avoids overflowing
    a quotient. An underflow here can only skip an optional attempt.
    """
    if not np.isscalar(x):
        return False
    z = complex(x)
    m = max(abs(z.real), abs(z.imag))
    if not m or m >= 2.**24:
        return False
    if m < 2.**-400:
        return True
    if not np.isscalar(neighbor):
        return False
    v = complex(neighbor)
    return m < max(abs(v.real), abs(v.imag))*2.**-1000


class DyadicSolver(FiveStageSolver):
    """Reuse one native verifier. The integer route needs no native seed."""

    _native_method = "accelerated"
    _normalize = staticmethod(_normalized)

    def __init__(self, verifier=None):
        super().__init__(DyadicVerifier() if verifier is None else verifier)

    def solve(self, a, tolerance=1.e-10):
        if not 0 < tolerance < 1:
            raise ValueError("expected a tolerance in (0,1)")
        n = len(a)-1
        if n > _NATIVE_LIMIT:
            from dyadic_restart import solve_integer
            result = solve_integer(a, 1-math.frexp(tolerance)[1])
            return FiveStageResult(result.roots, result.bound, result.bound, "local",
                                   result.method, result.stats)
        # At high accuracy a common extreme exponent may defeat a
        # useful seed. Normalize once, before trying any native solves.
        if n >= 3 and tolerance < 2.**-48 and getattr(a,"ndim",1)==1:
            scaled = self._normalize(a)
            if scaled is not None:
                r = self.solve(scaled,tolerance)
                r.detail = "normalized-"+r.detail
                return r
        if 1 <= n <= 2 and tolerance < 2.**-48:
            from dyadic_refine import low_degree
            answer = low_degree(a,tolerance)
            if answer is not None:
                return answer
        if n >= 3 and tolerance >= 2.**-48 and getattr(a,"ndim",1) == 1:
            # Check the endpoints before paying for a high-range product
            # and two unsuccessful refinements on a subnormal root.
            if _tiny(a[0],a[1]) or _tiny(a[-1],a[-2]):
                from dyadic_refine import endpoint
                answer = endpoint(self.verifier,a,tolerance)
                if answer is not None:
                    return answer
        if (n >= 1024 and 2.**-50 <= tolerance <= 1.5e-17*n
                and getattr(a,"ndim",1) == 1 and a[0] and a[-1]
                and hasattr(self.verifier, "split")):
            # When quantizing n roots can itself exhaust the budget,
            # keep the low bits of the original updates. The threshold
            # is only a routing hint. Always check the two-limb output.
            try:
                hi, lo, b = self.verifier.split(a,tolerance)
            except CheckedFailure as exc:
                if exc.status == -1:
                    raise
            else:
                from dyadic_refine import exact_sums
                return FiveStageResult(exact_sums(hi,lo),b.normwise,b.envelope,"local",
                                       "extended-"+b.label,None)
        if n >= 3 and tolerance < 2.**-48:
            # Avoid four attempts to certify a binary64 list at a target
            # that usually requires more than one limb per component.
            try:
                z, bounds, report = self.verifier.solve(a,1.e-10)
            except CheckedFailure as exc:
                if exc.status == -1:
                    raise
            else:
                if max(bounds.normwise,bounds.envelope) <= tolerance:
                    return FiveStageResult(z,bounds.normwise,bounds.envelope,
                                           "accelerated",bounds.label,report,
                                           relative=1.e-10 if bounds.first_bits == -5 else None)
                bits = 1-math.frexp(tolerance)[1]
                if bits <= 84:
                    from dyadic_refine import split
                    answer = split(self.verifier,a,z,tolerance,report)
                    if answer is not None:
                        return answer
                # Use the original guesses directly. A second binary64
                # solve cannot add significand bits to a candidate.
                return self._restart(a,bits,z,-6)
        result = super().solve(a, tolerance)
        if (2 <= n <= 160 and result.method == "accelerated" and result.relative is None
                and result.detail not in ("polygon", "orbit") and tolerance >= 2.**-48):
            # A genuine multiple zero precludes n disjoint single-root disks.
            # For inexpensive small factors try restoring exact counts. Keep
            # the verified result if the stronger check is inconclusive.
            try:
                enhanced = self._groups(a, tolerance, 1.e-10, repeated_only=True)
            except CheckedFailure as exc:
                if exc.status == -1:
                    raise
            except ArithmeticError:
                pass
            else:
                if enhanced is not None:
                    return enhanced
        return result

    def _simple(self, a, tolerance, target):
        if len(a) <= 1025:
            return self.verifier.polish(a,tolerance=tolerance,target=target)
        if target < 2.**-44:
            raise CheckedFailure(-6)
        z,_,report = self.verifier.solve(a,tolerance)
        result = self.verifier.match(a,z,tolerance=tolerance,target=min(2.**-26,target))
        result.report = report
        return result

    def _groups(self, a, tolerance, target, *, repeated_only=False):
        from exact_factors import square_free_groups
        a = np.asarray(a, dtype=complex if np.iscomplexobj(a) else float)
        zeros = int(np.flatnonzero(a)[0])
        if zeros == len(a)-1:
            return FiveStageResult(np.zeros(zeros,complex),0.,0.,"accelerated",
                                   "located-origins",None,relative=0.)
        groups = square_free_groups(a[zeros:])
        if not zeros and len(groups) == 1 and groups[0][1] == 1:
            if repeated_only:
                return None
            return self._simple(a,tolerance,target)
        relative = 0.
        parts = [np.zeros(zeros,complex)]
        for factor, count in groups:
            located = self._simple(factor,tolerance,target)
            parts.append(np.repeat(located.roots,count))
            relative = max(relative,located.relative)
        roots = np.concatenate(parts)
        nb, eb, via = self.verifier.check(a,roots,tolerance)
        if not (nb <= tolerance and eb <= tolerance):
            raise CheckedFailure(-6)
        return FiveStageResult(roots,nb,eb,"accelerated","groups-"+via,None,relative=relative)

    def locate(self, a, tolerance=1.e-10, *, target=1.e-10, refine=True):
        """Also require matching the original roots. May raise ArithmeticError.

        At most 1048576 roots. Exact zeros are matched at the origin. The
        relative bound is with respect to the exact nonzero roots, counting
        multiplicities. Through degree 8192 the optional final attempt
        can use ball arithmetic. Large searches may decline.
        """
        a = np.asarray(a, dtype=complex if np.iscomplexobj(a) else float)
        if (a.ndim != 1 or not 1 <= len(a) <= (1<<20)+1 or not np.all(np.isfinite(a))
                or not a[-1] or not 0 < tolerance < 1 or not 0 < target <= 1.e-6):
            raise ValueError("expected a finite polynomial of degree at most 1048576, "
                             "tolerance in (0,1) and target in (0,1e-6]")
        if 2 <= len(a) <= 3 and a[0] and min(tolerance,target) < 2.**-48:
            from dyadic_refine import low_degree
            answer = low_degree(a,tolerance,target)
            if answer is not None:
                return answer
        if len(a) >= 3 and a[0] and (not a[1] or len(a) <= 2049):
            try:
                result = self.verifier.ring(a,tolerance)
            except CheckedFailure:
                pass
            else:
                if result.relative is not None and result.relative <= target:
                    return result
        if len(a) > 1025:
            offset = int(np.flatnonzero(a)[0])
            if offset == len(a)-1:
                return self._groups(a,tolerance,target)
            try:
                result = self._simple(a[offset:],tolerance,target)
            except ArithmeticError as exc:
                if getattr(exc,"status",None) == -1:
                    raise
            else:
                if offset:
                    result.roots = np.r_[np.zeros(offset,complex),result.roots]
                return result
        try:
            if len(a) > 1025:
                result = self._groups(a,tolerance,target,repeated_only=True)
                if result is None:
                    raise CheckedFailure(-6)
                return result
            return self._groups(a,tolerance,target)
        except ArithmeticError as exc:
            if getattr(exc,"status",None) == -1:
                raise
            # A linear or quadratic factor can have roots outside the
            # binary64 exponent range even for an ordinary target. The
            # exact zero factors preserve both metrics and the matching.
            if refine:
                start = int(np.flatnonzero(a)[0])
                if 2 <= len(a)-start <= 3:
                    from dyadic_refine import low_degree
                    result = low_degree(a[start:],tolerance,target)
                    if result is not None:
                        if start:
                            from flint import acb
                            result.roots = [acb(0)]*start + result.roots
                        return result
            if not refine or len(a)>8193:
                raise
        from accurate import solve_accurate
        result = solve_accurate(a,tolerance=min(tolerance,target),
                                library=self.verifier.dll._name)
        return FiveStageResult(result.roots,result.normwise,result.envelope,"accelerated",
                               "located-refined",result.groups,relative=result.relative)

    def _original_disks(self, a, guesses, bits):
        """Try disjoint disks of the original polynomial or a verified factor."""
        from dyadic_refine import corrections
        from dyadic_disks import refine
        if guesses is None:
            return None
        def adjust(x,w):
            return corrections(self.verifier,x,w)
        return refine(a,guesses,bits,corrections=adjust,select=True)

    def _original_groups(self, a, bits):
        """Restore exact multiplicities with one common root error budget."""
        from exact_factors import square_free_groups
        from dyadic_restart import Restart, RestartStats
        from flint import acb
        a = np.asarray(a,dtype=complex if np.iscomplexobj(a) else float)
        offset = int(np.flatnonzero(a)[0])
        n = len(a)-1-offset
        if n < 2:
            return None
        groups = square_free_groups(a[offset:])
        if len(groups)==1 and groups[0][1]==1:
            return None
        roots = [acb(0)]*offset
        stats = RestartStats(disks=n)
        for factor,m in groups:
            # Each call aims at 2^(-b-2T-10) before rounding allowances,
            # using T of the expanded polynomial, even for a linear factor.
            b = bits+2*(n.bit_length()-(len(factor)-1).bit_length())
            if b > 1074:
                return None
            try:
                z,_,_ = self.verifier.solve(factor,1.e-10)
            except CheckedFailure as exc:
                if exc.status == -1:
                    raise
                z = exc.candidate
            result = self._original_disks(factor,z,b)
            if result is None:
                return None
            roots.extend(v for v in result.roots for _ in range(m))
            stats.sweeps = max(stats.sweeps,result.stats.sweeps)
            stats.models += result.stats.models
        if len(roots)!=len(a)-1:
            return None
        return Restart(roots,math.ldexp(1.,-bits),stats,"integer-groups")

    def _seeded(self, a, bits, guesses):
        # An exact duplicate cannot give two disjoint single-root disks.
        # Try restoring its multiplicity before building angular models.
        if guesses is not None:
            v = np.asarray(guesses,dtype=complex)
            v = np.sort(v[v!=0],kind="stable")
            duplicate = np.any(v[1:]==v[:-1])
            if not duplicate:
                result = self._original_disks(a,guesses,bits)
                if result is not None:
                    return result
        try:
            return self._original_groups(a,bits)
        except CheckedFailure as exc:
            if exc.status == -1:
                raise
        except ArithmeticError:
            pass
        return None

    def _restart(self, a, bits, guesses, status):
        if len(a)-1 > _ANGULAR_LIMIT:
            # The angular seed kernels and forward matching retain
            # their separate size limits. The extended Fourier tree
            # supports both the original and the two-limb lists.
            if guesses is not None and bits<=84:
                from dyadic_refine import split
                answer = split(self.verifier,a,guesses,math.ldexp(1.,-bits),None,
                               native_status=status)
                if answer is not None:
                    return answer
            from dyadic_restart import solve_integer
            r = solve_integer(a,bits)
            return FiveStageResult(r.roots,r.bound,r.bound,"local",r.method,r.stats,status)
        if bits <= 51 and 3 <= len(a)-1 <= 4096:
            from dyadic_modular import attempt
            answer = attempt(self.verifier, a, bits)
            if answer is not None:
                answer.native_status = status
                return answer
        if len(a)>_SHORTCUT_LIMIT+1 and guesses is None:
            start = int(np.flatnonzero(a)[0])
            hint = getattr(self.verifier,"_bounded_hint",None)
            if start < len(a)-1 and hint is not None:
                v = hint(a[start:])
                if v is not None:
                    guesses = np.r_[np.zeros(start),v] if start else v
        if len(a)>2 and (guesses is not None or bits>51 or len(a)>_SHORTCUT_LIMIT+1):
            result = self._seeded(a,bits,guesses)
            if result is not None:
                # Round an unrepresentably small relative bound up, never to 0.
                t = result.stats.disks.bit_length()
                relative = math.ldexp(1.,max(-1074,-bits-2*t-7))
                return FiveStageResult(result.roots,result.bound,result.bound,"local",
                                       result.method,result.stats,status,relative=relative)
        return super()._restart(a, bits, guesses, status)

    def _recover(self, a, bits, guesses):
        # Try the exact two-endpoint change before invoking the
        # interval scouts. Its disk proof does not use their budgets.
        if 24 <= len(a)-1 <= _ANGULAR_LIMIT:
            from dyadic_preset import attempt
            result = attempt(a,bits)
            if result is not None:
                return result
        if guesses is not None and len(a) > _SHORTCUT_LIMIT+1 and bits <= 84:
            from dyadic_refine import split
            from local_recovery import Recovery, SearchStats, _split
            answer = split(self.verifier,a,guesses,math.ldexp(1.,-bits),None)
            if answer is not None:
                return Recovery(answer.roots,max(answer.normwise,answer.envelope),
                                answer.detail,SearchStats())
            try:
                result = _split(list(map(complex,a)),0,bits,guesses,
                                self.verifier._corrections,SearchStats())
            except (ValueError, ArithmeticError):
                result = None
            if result is not None:
                return result
        if len(a) <= _SHORTCUT_LIMIT+1:
            from local_recovery import recover
            try:
                result = recover(a, bits, guesses=guesses, shortcuts_only=True,
                                 propose=getattr(self.verifier, "_bounded_hint", None),
                                 corrections=getattr(self.verifier, "_corrections", None))
            except (ArithmeticError, ValueError, np.linalg.LinAlgError):
                result = None
            if result is not None:
                return result
        else:
            # The chart scout can work from coefficients alone. In
            # particular, preserve this option when a large native solve
            # supplied no finite guesses or a repeated center.
            from local_recovery import _early, grouped_support, SearchStats
            offset = int(np.flatnonzero(a)[0])
            row = list(map(complex,a[offset:]))
            if len(row)>1:
                try:
                    result = _early(row,offset,grouped_support(row,"two"),
                                    bits,SearchStats(),guesses)
                except (ValueError,ArithmeticError,np.linalg.LinAlgError):
                    result = None
                if result is not None:
                    return result
        from dyadic_restart import solve_integer
        return solve_integer(a, bits)


@lru_cache(maxsize=1)
def _solver():
    return DyadicSolver()


def solve_accelerated(a, tolerance=1.e-10):
    """Return the full certified list, using extra exponent/precision if needed."""
    return _solver().solve(a, tolerance)


def verify_accelerated(a, roots, tolerance=1.e-10, *, exponents=None, low=None):
    """Check a supplied list, with guaranteed acceptance at 1% slack.

    Use low=lo for the exact sums roots[j]+lo[j], or exponents=e for
    roots[j]*2**e[j]. Keep both arrays in their original precision.
    """
    return _solver().verifier.certify(a,roots,tolerance,exponents=exponents,low=low)


def locate_accelerated(a, tolerance=1.e-10, *, target=1.e-10, refine=True):
    """Opt in to a checked forward match in addition to both global bounds."""
    return _solver().locate(a,tolerance,target=target,refine=refine)
