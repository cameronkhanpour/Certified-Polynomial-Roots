"""ctypes interface to the optional GMP global coefficient checker."""
import ctypes as ct
import math
from pathlib import Path

import numpy as np

from recovery import LIBEXT, Report


class Bounds(ct.Structure):
    _fields_ = [("normwise", ct.c_double), ("envelope", ct.c_double),
                ("first_bits", ct.c_int), ("last_bits", ct.c_int)]

    @property
    def label(self):
        if self.first_bits == -11:
            return "band-direct"
        if self.first_bits == -10:
            return "band"
        if self.first_bits == -9:
            return "exponents"
        if self.first_bits == -8:
            return "rings"
        if self.first_bits == -7:
            return "powers"
        if self.first_bits == -6:
            return "samples"
        if self.first_bits == -5 and self.last_bits != -5:
            base = Bounds(self.normwise,self.envelope,self.last_bits,self.last_bits)
            return "located-"+base.label
        if self.first_bits == -4:
            return "polygon"
        if self.first_bits == -3:
            return "wide"
        if self.first_bits == -2:
            return "arcs"
        if self.first_bits == -1:
            return "orbit"
        if not self.first_bits:
            return "compensated"
        tag = "packed-" + str(self.first_bits)
        if self.last_bits != self.first_bits:
            tag += "+" + str(self.last_bits)
        return tag


class ScaledReport(ct.Structure):
    _fields_ = [("normwise", ct.c_double), ("envelope", ct.c_double),
                ("blocks", ct.c_int), ("tilted", ct.c_int),
                ("largest_block", ct.c_int), ("max_qr", ct.c_int), ("trimmed", ct.c_int)]


class CheckedFailure(ArithmeticError):
    """Keep the native status available for callers with a recovery path."""

    def __init__(self, status, scaled=False, *, candidate=None):
        self.status = status
        self.scaled = scaled
        # A failed global check may still supply guesses. Never expose
        # uninitialized or partially written output after a solver failure.
        self.candidate = candidate
        tag = "scaled" if scaled else "checked"
        super().__init__(f"{tag} C solve returned {status}")


class PackedVerifier:
    """Check a candidate or call the combined bounded solve and check."""

    def __init__(self, path=f"build/libpolyroots_check.{LIBEXT}"):
        self.dll = ct.CDLL(str(Path(path).resolve()))
        ptr, integer, number = ct.c_void_p, ct.c_int, ct.c_double
        self.fn = self.dll.polyroots_bound_product
        self.fn.argtypes = [integer, ptr, ptr, integer, ct.POINTER(number), ct.POINTER(number)]
        self.fn.restype = integer
        self.automatic = self.dll.polyroots_check_candidate
        self.automatic.argtypes = [integer, ptr, ptr, number, ct.POINTER(Bounds)]
        self.automatic.restype = integer
        self.solvers = {}
        for tag in ("real", "complex"):
            fn = getattr(self.dll, f"polyroots_solve_{tag}_checked")
            fn.argtypes = self.automatic.argtypes + [ct.POINTER(Report)]
            fn.restype = integer
            self.solvers[tag] = fn

    def _native_solve(self, tag, n, a, z, tolerance, bounds, report):
        return self.solvers[tag](n, a.ctypes.data, z.ctypes.data, tolerance,
                                 ct.byref(bounds), ct.byref(report))

    def solve(self, a, tolerance=1.e-10):
        """Return the binary64 list, bounds and solver report, or raise."""
        tag = "complex" if np.iscomplexobj(a) else "real"
        a = np.ascontiguousarray(a, dtype=np.complex128 if tag == "complex" else np.float64)
        if a.ndim != 1 or not 0 < len(a) < 2**31 or not 0 < tolerance < 1:
            raise ValueError("expected a coefficient vector and tolerance in (0,1)")
        z = np.empty(len(a)-1, np.complex128)
        b, r = Bounds(), Report()
        status = self._native_solve(tag, len(z), a, z, tolerance, b, r)
        if status == -4:
            raise ValueError("invalid coefficients or unsupported degree")
        if status:
            raise CheckedFailure(status, candidate=z if status == -6 else None)
        return z, b, r

    _scaled_symbol = "polyroots_solve_scaled_checked"

    def solve_scaled(self, a, tolerance=1.e-10):
        """Return (mantissas, exponents, report) with two global bounds.

        Root j means mantissas[j] times 2**exponents[j]. Converting
        to binary64 can invalidate either bound, including by overflow.
        """
        a = np.ascontiguousarray(a, dtype=np.complex128)
        if a.ndim != 1 or not 0 < len(a) < 2**31 or not 0 < tolerance < 1:
            raise ValueError("expected a coefficient vector and tolerance in (0,1)")
        z = np.empty(len(a)-1, np.complex128)
        e = np.empty(len(z), np.intc)
        fn = getattr(self.dll, self._scaled_symbol)
        fn.argtypes = [ct.c_int, ct.c_void_p, ct.c_void_p, ct.c_void_p, ct.c_double,
                       ct.POINTER(ScaledReport)]
        fn.restype = ct.c_int
        r = ScaledReport()
        status = fn(len(z), a.ctypes.data, z.ctypes.data, e.ctypes.data, tolerance, ct.byref(r))
        if status == -4:
            raise ValueError("invalid coefficients or unsupported degree")
        if status:
            raise CheckedFailure(status, scaled=True)
        return z, e, r

    def _corrections(self, a, guesses):
        """Keep the Newton correction separate until the dyadic check."""
        fn = getattr(self.dll, "fast_ea_corrections", None)
        if fn is None:  # Older libraries can still run the local solver.
            return None
        fn.argtypes = [ct.c_int, ct.c_void_p, ct.c_void_p, ct.c_void_p]
        fn.restype = ct.c_int
        a = np.ascontiguousarray(a, dtype=np.complex128)
        z = np.ascontiguousarray(guesses, dtype=np.complex128)
        if a.ndim != 1 or z.shape != (len(a)-1,) or not np.all(np.isfinite(z)):
            return None
        step = np.empty_like(z)
        if fn(len(z), a.ctypes.data, z.ctypes.data, step.ctypes.data):
            return None
        return step

    def _bounded_hint(self, a):
        """Fresh numerical proposals on a rounded nearby polynomial.

        No recursive calls to Checked. This list is never returned directly.
        """
        a = np.ascontiguousarray(a, dtype=np.complex128)
        if (a.ndim != 1 or not 1 < len(a) < 2**31 or not np.all(np.isfinite(a))
                or not a[-1] or not a[0]):
            return None
        fn = self.dll.polyroots_solve_complex_bounded
        fn.argtypes = [ct.c_int, ct.c_void_p, ct.c_void_p, ct.POINTER(Report)]
        fn.restype = ct.c_int
        z = np.empty(len(a)-1, np.complex128)
        if fn(len(z), a.ctypes.data, z.ctypes.data, ct.byref(Report())):
            return None
        return z

    def check(self, a, roots, tolerance=1.e-10, *, precision=None, sort=True):
        """Return bounds when finite. Compare both with the requested tolerance."""
        a = np.ascontiguousarray(a, dtype=np.complex128)
        z = np.ascontiguousarray(roots, dtype=np.complex128)
        if (a.ndim != 1 or z.ndim != 1 or len(a) != len(z)+1 or not a[-1] or
                len(z) >= 2**31-1 or not np.all(np.isfinite(a)) or
                not np.all(np.isfinite(z)) or not 0 < tolerance < 1):
            raise ValueError("expected finite input and full list with tolerance in (0,1)")
        args = len(z), a.ctypes.data
        if precision is None:
            if not sort:
                raise ValueError("unsorted products require an explicit precision")
            b = Bounds()
            status = self.automatic(*args, z.ctypes.data, tolerance, ct.byref(b))
            if status in (0, -6) and math.isfinite(max(b.normwise, b.envelope)):
                return b.normwise, b.envelope, b.label
        elif isinstance(precision, int) and precision in range(64, 2689, 32):
            if sort:
                z = z[np.argsort(np.angle(z), kind="stable")]
            x, y = ct.c_double(), ct.c_double()
            status = self.fn(*args, z.ctypes.data, precision, ct.byref(x), ct.byref(y))
            if not status and math.isfinite(max(x.value, y.value)):
                return x.value, y.value, "packed-"+str(precision)
        else:
            raise ValueError("expected 64 to 2688 precision bits in steps of 32")
        raise ArithmeticError(f"integer check inconclusive (status {status})")
