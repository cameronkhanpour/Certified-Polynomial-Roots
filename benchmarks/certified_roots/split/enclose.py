"""High-precision dense refinement with disjoint root disks.

The returned coordinates are exact sums of two binary64 limbs per component.
Use only in the default backward problem.
"""
from __future__ import annotations

import ctypes as ct
from collections.abc import Sequence
from dataclasses import dataclass
from functools import lru_cache
from math import frexp, ldexp, sqrt
from operator import index
from pathlib import Path
from time import perf_counter_ns

import numpy as np
from flint import acb, arb

from five_stage import FiveStageResult
from recovery import LIBEXT
from select_roots import _inputs
from . import tiles
from .local import Retry


def _sum(a, b):
    # Converting a+b in the current arb precision could round. Form a
    # single dyadic instead, including for coordinates very close to zero.
    x, s = float(a).as_integer_ratio()
    y, t = float(b).as_integer_ratio()
    d = max(s, t)
    return arb((x * (d // s) + y * (d // t), 1 - d.bit_length()))


class Refined(Sequence):
    """One exact real pair and one exact imaginary pair per point."""

    def __init__(self, limbs):
        self.limbs = limbs

    def __len__(self):
        return len(self.limbs)

    def __getitem__(self, i):
        if isinstance(i, slice):
            return [self[j] for j in range(*i.indices(len(self)))]
        a, b, x, y = self.limbs[index(i)]
        return acb(_sum(a, b), _sum(x, y))

    def parts(self):
        """Return high and low complex arrays for independent product checks."""
        a, b, x, y = self.limbs.T
        return a + 1j * x, b + 1j * y


@dataclass(frozen=True)
class Report:
    evaluations: int
    central: int
    grid_bytes: int
    other_bytes: int
    workers: int
    rings: int
    horner_terms: int
    grid_size: int
    butterflies: int
    weights: int
    max_radius: float
    projection: float
    proposal_stats: tuple[int, ...]


def _load(path, *, focus=False):
    f = getattr(ct.CDLL(str(path)), "certified_roots_focus" if focus else "certified_roots_enclose")
    f.argtypes = (ct.c_void_p,) * 2 + (ct.c_int,) * 3 + (ct.c_void_p,) * 3
    f.restype = ct.c_int
    return f


@lru_cache(maxsize=2)
def _native(focus=False):
    library = "certified_roots_focus." if focus else "certified_roots_enclose."
    try:
        return _load(
            Path(__file__).resolve().parents[3] / "build" / (library + LIBEXT), focus=focus
        )
    except (AttributeError, OSError):
        return None


def _distinct(limbs, errors):
    """One successful separating projection proves all root labels differ."""
    a, b, x, y = limbs.T
    if not (np.isfinite(limbs).all() and np.min(errors) > 0 and np.max(errors) < 2.0**-44):
        raise Retry("invalid coordinate enclosure")
    gap = 8.0 * float(np.max((np.abs(a) + np.abs(x)) * (errors + 2.0**-53)))
    if not gap > 0:
        raise Retry("unresolved coordinate range")
    for slope in (0.5, -0.125, 0.6875, -0.96875):
        u = a + slope * x
        u.sort()
        if float(np.min(np.diff(u))) > gap:
            return slope
    raise Retry("projected disks overlap")


def _scale_row(c):
    """Reversible scaling. Use a normal binary power in both directions when possible."""
    data = c.view(np.float64)
    peak = max(abs(float(data.min())), abs(float(data.max())))
    e = frexp(peak)[1]
    with np.errstate(under="ignore", over="ignore"):
        if -1022 <= e <= 1022:
            v = data * ldexp(1.0, -e)
            recovered = v * ldexp(1.0, e)
        else:
            # The two scalar powers may not both be representable.
            v = np.ldexp(data, -e)
            recovered = np.ldexp(v, e)
    if not np.array_equal(recovered.view(np.uint64), data.view(np.uint64)):
        raise Retry("coefficient normalization is inexact")
    return v.view(c.dtype)


def _normalized(c):
    return np.ascontiguousarray(_scale_row(c), dtype=np.complex128)


def _refine(
    c, z, tolerance, workers, counts=(), *, focus=False, compact=False, short_sweep=False,
    paired=False,
):
    n = len(c) - 1
    if not 4096 <= n <= 2**20 or not c[0]:
        raise Retry("expected degree 4096 through 2^20 with nonzero endpoints")
    workers = index(workers)
    if not 1 <= workers <= 64:
        raise ValueError("expected 1 through 64 CPU workers")
    if compact or short_sweep or paired:
        from .compact import _kernel, _paired_kernel, _short_kernel

        if not focus:
            raise ValueError("compact refinement requires Focus")
        f = _paired_kernel() if paired else _short_kernel() if short_sweep else _kernel()
    else:
        f = _native(focus)
    if f is None:
        raise Retry(
            "build the optional focus library first"
            if focus
            else "build the optional enclosure library first"
        )
    z = np.ascontiguousarray(z, dtype=np.complex128)
    if z.shape != (n,) or not np.isfinite(z).all():
        raise ValueError("expected one finite candidate per root")
    start = perf_counter_ns()
    v = _normalized(c)
    limbs = np.empty((n, 4))
    errors = np.empty(n)
    stats = np.zeros(10, np.uint64)
    code = f(
        v.ctypes.data,
        z.ctypes.data,
        n,
        c.dtype.kind == "f",
        workers,
        limbs.ctypes.data,
        errors.ctypes.data,
        stats.ctypes.data,
    )
    result, elapsed, check = _finish(code, limbs, errors, stats, tolerance, counts, start, focus)
    if paired:
        result.detail = "roots-paired"
    elif short_sweep:
        result.detail = "roots-short-sweep"
    elif compact:
        result.detail = "roots-compact"
    return result, elapsed, check


def _finish(code, limbs, errors, stats, tolerance, counts, start, focus):
    """Distinctness and energy for one common reference polynomial."""
    n = len(limbs)
    if code == -102:
        raise MemoryError("disk grid allocation")
    cells = focus and code == 1
    if code != 0 and not cells:
        raise Retry(f"unresolved root disk ({code})")
    middle = perf_counter_ns()
    # Zero denotes the native two-dimensional cell certificate. On a
    # collision, retry the existing projection test on the same points.
    slope = 0.0 if cells else _distinct(limbs, errors)
    squared = float(np.sum(errors * errors, dtype=np.float64))
    delta = (1.0 + 2.0**-26) * (2 * (n + 1)) * sqrt(squared)
    if not 0 < delta <= min(1.0, tolerance):
        raise Retry("disk energy exceeds tolerance")
    end = perf_counter_ns()
    report = Report(*map(int, stats), float(errors.max()), slope, counts)
    result = FiveStageResult(
        Refined(limbs), delta, delta, "local", "roots-focus" if focus else "roots-enclose", report
    )
    return result, (middle - start) * 1e-6, (end - middle) * 1e-6


def refine(a, candidates, tolerance=1.0e-10, *, workers=1, focus=False):
    """Refine untrusted guesses or raise Retry. The bound is for the new list."""
    c, tol = _inputs(a, tolerance)
    return _refine(c, candidates, tol, workers, focus=focus)[0]


def attempt(c, tol, workers, checks, info, *, focus=False):
    start = perf_counter_ns()
    z, counts, _, _, _ = tiles._proposal(c, workers, False, sweep=True)
    middle = perf_counter_ns()
    return certify(c, z, tol, checks, counts, info, (middle - start) * 1e-6, focus=focus)


def certify(c, z, tol, checks, counts, info, proposal_ms, *, focus):
    """Use the same unchecked sweep candidates as the direct product test."""
    answer, refine_ms, check_ms = _refine(c, z, tol, checks, counts, focus=focus)
    if info is not None:
        info.update(
            used="focus" if focus else "enclose",
            workers=counts[-1],
            verification_workers=answer.report.workers,
            proposal_ms=proposal_ms,
            refine_ms=refine_ms,
            distinct_ms=check_ms,
        )
    return answer
