"""An opt-in, globally checked root solver using the bounded C interface.

Run from benchmarks/ or add that directory to sys.path. python-flint and
numpy are required. An optional pwpoly adapter can take over when the fast
result is unavailable or fails verification. No large companion QR is used.
"""
from dataclasses import dataclass
import math
import os

import numpy as np

from circle_check import circle_errors
from packed_check import PackedVerifier
from pwpoly_compare import PiecewiseSolver
from recovery import Library, LIBEXT
from verify_roots import backward_errors


@dataclass
class CheckedRoots:
    roots: np.ndarray
    method: str
    normwise: float
    envelope: float
    attempts: int
    verified_by: str


def check_coefficients(a, roots, *, verifier="auto", bits=64, tolerance=1e-10):
    """Enclose both global errors. Return the verifier that produced the bounds."""
    if isinstance(verifier, PackedVerifier):
        return verifier.check(a, roots, tolerance=tolerance)
    if verifier == "auto":
        for ordering in ("angle", "annuli", "moments"):
            try:
                nb, eb, _, prec = backward_errors(a, roots, max_bits=192, ordering=ordering)
                tag = "product" if ordering == "angle" else ordering
                return nb, eb, f"{tag}-{prec}"
            except ArithmeticError:
                continue
    elif verifier in ("direct", "annuli", "moments"):
        ordering = "angle" if verifier == "direct" else verifier
        nb, eb, _, prec = backward_errors(a, roots, ordering=ordering)
        tag = "product" if ordering == "angle" else ordering
        return nb, eb, f"{tag}-{prec}"
    elif verifier != "circles":
        raise ValueError("unknown verification method")
    nb, eb, _, _ = circle_errors(a, roots, bits=bits)
    return nb, eb, "circles"


def solve_checked(a, *, tolerance=1e-10, library=f"build/libpolyroots.{LIBEXT}",
                  pwpoly=None, budgets=(40, 56, 72), seed=None, verifier="auto",
                  support="grouped"):
    """Return a checked complete list for the *binary64* input or raise.

    The tolerance applies to BOTH global backward errors. Pass a path to
    pwbridge or a PiecewiseSolver as pwpoly to enable the optional fallback.
    By default its grid uses the system random source. An integer seed is
    useful for reproducibility. The default perturbation groups require at
    most four independent draws. A finite budget can be exhausted. This
    interface never claims that every input is solvable at this precision.
    The default 'auto' tries three product orders at 192 bits before
    switching to circles on inconclusive reconstruction. 'direct',
    'annuli' and 'moments' allow precision doubling at a fixed ordering.
    'circles' always uses the sampling method. A PackedVerifier instance
    selects a separate optional fixed-budget checker based on GMP.
    """
    a = np.asarray(a, dtype=np.complex128 if np.iscomplexobj(a) else np.float64)
    if a.ndim != 1 or not len(a) or not np.all(np.isfinite(a)) or not a[-1]:
        raise ValueError("expected ascending finite coefficients with nonzero leading term")
    if not 0 < tolerance < 1 or (not isinstance(verifier, PackedVerifier) and
                                verifier not in ("auto", "direct", "annuli", "moments", "circles")):
        raise ValueError("expected tolerance in (0,1) and a supported verification method")
    start = int(np.flatnonzero(a)[0])
    n = len(a) - 1
    if start == n:
        return CheckedRoots(np.zeros(n, np.complex128), "monomial", 0., 0., 0, "exact")
    attempts, reason = 0, ""
    bits = max(64, math.ceil(-math.log2(tolerance)) + 12)

    def verify(roots, method):
        nonlocal reason
        try:
            nb, eb, via = check_coefficients(a, roots, verifier=verifier, bits=bits,
                                              tolerance=tolerance)
        except (ValueError, ArithmeticError) as exc:
            reason = str(exc)
            return None
        if nb <= tolerance and eb <= tolerance:
            return CheckedRoots(roots, method, nb, eb, attempts, via)
        reason = f"{method} exceeded tolerance (2-norm {nb:.3g}, envelope {eb:.3g})"
        return None

    fast = Library(library, bounded=True)
    status, roots, _, _ = fast.solve(a)
    attempts += 1
    if not status:
        result = verify(roots, "bounded solver")
        if result is not None:
            return result
    else:
        reason = f"bounded solver returned status {status}"
    if pwpoly is not None:
        if isinstance(pwpoly, (str, os.PathLike)):
            pwpoly = PiecewiseSolver(pwpoly)
        eta_bits = max(52, bits - 9)
        for i, m in enumerate(budgets):
            if m <= 0:
                raise ValueError("expected a positive isolation budget")
            attempts += 1
            roots, info = pwpoly.attempt(a[start:], m, None if seed is None else seed+i,
                                         eta_bits, mode=support)
            if info["status"] or len(roots) != n-start:
                reason = f"pwpoly isolated {len(roots)} of {n-start} at m={m}"
                continue
            result = verify(np.pad(roots, (start, 0)), f"grid + pwpoly m={m}")
            if result is not None:
                return result
    raise ArithmeticError(f"could not certify a root set after {attempts} attempt(s), {reason}")
