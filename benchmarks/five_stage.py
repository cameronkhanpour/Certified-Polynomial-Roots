"""Checked native roots with a deterministic variable-precision restart.

Use ascending coefficients. Keep the representation in FiveStageResult;
converting a scaled or local answer to complex128 can void its certificate.
"""
from dataclasses import dataclass
from functools import lru_cache
import math

import numpy as np

from packed_check import CheckedFailure, PackedVerifier


@dataclass(slots=True)
class FiveStageResult:
    roots: np.ndarray | list
    normwise: float
    envelope: float
    method: str
    detail: str
    report: object
    native_status: int = 0
    exponents: np.ndarray | None = None
    relative: float | None = None  # optional additional root-matching guarantee

    def dyadic_roots(self):
        """Return a uniform list of exact acb points, including powers of two."""
        if self.method == "local":
            return list(self.roots)
        from flint import acb, arb, ctx
        with ctx.workprec(max(64, ctx.prec)):
            if self.exponents is None:
                return [acb(complex(z)) for z in self.roots]
            return [acb(complex(z))*arb((1, int(e)))
                    for z, e in zip(self.roots, self.exponents)]


# QR nonconvergence, unresolved bounded solve, range, inconclusive check.
# Never turn invalid input or an allocation failure into a numerical retry.
_RECOVERABLE = {-2, -3, -5, -6}


class FiveStageSolver:
    """Reuse one loaded C library. No FLINT work on a native success."""

    _native_method = "checked"

    def __init__(self, verifier=None):
        self.verifier = PackedVerifier() if verifier is None else verifier

    def solve(self, a, tolerance=1.e-10):
        """Bound both global coefficient errors by tolerance or raise."""
        try:
            z, bounds, report = self.verifier.solve(a, tolerance)
        except CheckedFailure as exc:
            if exc.status not in _RECOVERABLE:
                raise
            status, guesses = exc.status, exc.candidate
        else:
            return FiveStageResult(z, bounds.normwise, bounds.envelope,
                                   self._native_method, bounds.label, report,
                                   relative=1.e-10 if getattr(bounds, "first_bits", 0) == -5 else None)

        # An inexpensive extension of stage 4 for widely separated scales.
        if status == -5:
            try:
                z, e, r = self.verifier.solve_scaled(a, tolerance)
            except CheckedFailure as exc:
                if exc.status not in _RECOVERABLE:
                    raise
            else:
                return FiveStageResult(z, r.normwise, r.envelope, "scaled",
                                       "blocks", r, status, e)

        # Round the requested accuracy up to a whole bit, even at powers of 2.
        bits = 1 - math.frexp(tolerance)[1]
        return self._restart(a, bits, guesses, status)

    def _restart(self, a, bits, guesses, status):
        result = self._recover(a, bits, guesses)
        return FiveStageResult(result.roots, result.bound, result.bound, "local",
                               result.method, result.stats, status)

    def _recover(self, a, bits, guesses):
        from local_recovery import recover
        return recover(a, bits, guesses=guesses,
                       propose=getattr(self.verifier, "_bounded_hint", None),
                       corrections=getattr(self.verifier, "_corrections", None))


@lru_cache(maxsize=1)
def _default():
    return FiveStageSolver()


def solve_five_stage(a, tolerance=1.e-10):
    return _default().solve(a, tolerance)
