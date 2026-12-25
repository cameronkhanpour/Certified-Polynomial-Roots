"""Bounded FFT proposals on logarithmic and Cayley charts.

The native part can lose, duplicate or perturb roots. Every returned list
passes an independent baseline product check on the original coefficients
or on an exactly reversible power-of-two rescaling of them.
There are no calls to a global root solver inside this branch.
"""
from __future__ import annotations

import ctypes as ct
from dataclasses import dataclass
from functools import lru_cache
from math import frexp
from operator import index
from pathlib import Path
from time import perf_counter_ns

import numpy as np

from five_stage import FiveStageResult
from recovery import LIBEXT
from select_roots import _verify_selected
from .local import Retry


@dataclass(frozen=True)
class TileReport:
    ratio_tests: int
    searches: int
    laguerre_steps: int
    newton_steps: int
    abandoned_searches: int
    butterflies: int  # equivalent complex radix-two butterflies
    scratch_bytes: int  # native heap, excluding input and output
    cells: int
    workers: int
    input_shift: int  # verified polynomial is 2**input_shift times the original
    cluster_size: int
    product: object
    sweep: bool = False

    @property
    def search_steps(self):
        """Includes safeguarded Halley steps on the sweep path."""
        return self.laguerre_steps


@lru_cache(maxsize=1)
def _native():
    path = Path(__file__).resolve().parents[3] / "build" / ("certified_roots_tiles." + LIBEXT)
    try:
        f = ct.CDLL(str(path)).certified_roots_tile_propose
    except (AttributeError, OSError):
        return None
    f.argtypes = (ct.c_void_p, ct.c_int, ct.c_void_p, ct.c_int, ct.c_int, ct.c_void_p)
    f.restype = ct.c_int
    return f


@lru_cache(maxsize=1)
def _sweep():
    native = _native()
    if native is None:
        return None
    path = Path(__file__).resolve().parents[3] / "build" / ("certified_roots_tiles." + LIBEXT)
    try:
        f = ct.CDLL(str(path)).certified_roots_tile_sweep
    except (AttributeError, OSError):
        return None
    f.argtypes = native.argtypes
    f.restype = ct.c_int
    return f


_SHORT_LIBRARY = Path(__file__).resolve().parents[3] / "build" / ("certified_roots_short_sweep." + LIBEXT)


@lru_cache(maxsize=1)
def _short_sweep():
    try:
        f = ct.CDLL(str(_SHORT_LIBRARY)).certified_roots_tile_sweep
    except (AttributeError, OSError) as exc:
        raise Retry("build the optional --short-sweep library") from exc
    f.argtypes = (ct.c_void_p, ct.c_int, ct.c_void_p, ct.c_int, ct.c_int, ct.c_void_p)
    f.restype = ct.c_int
    return f


_SPARE_LIBRARY = Path(__file__).resolve().parents[3] / "build" / ("certified_roots_spare_sweep." + LIBEXT)


@lru_cache(maxsize=1)
def _spare_sweep():
    try:
        f = ct.CDLL(str(_SPARE_LIBRARY)).certified_roots_tile_sweep_spare
    except (AttributeError, OSError) as exc:
        raise Retry("rebuild --short-sweep to enable moment proposals") from exc
    f.argtypes = (ct.c_void_p, ct.c_int, ct.c_void_p, ct.c_int, ct.c_int, ct.c_void_p, ct.c_int)
    f.restype = ct.c_int
    return f


@lru_cache(maxsize=1)
def _hint_polish():
    try:
        f = ct.CDLL(str(_SPARE_LIBRARY)).certified_roots_hint_polish
    except (AttributeError, OSError) as exc:
        raise Retry("rebuild --short-sweep to polish the moment proposals") from exc
    f.argtypes = (ct.c_void_p, ct.c_int, ct.c_void_p, ct.c_int, ct.c_int)
    f.restype = ct.c_int
    return f


@lru_cache(maxsize=1)
def _clusters():
    path = Path(__file__).resolve().parents[3] / "build" / ("certified_roots_tiles." + LIBEXT)
    if _native() is None:
        return None
    try:
        f = ct.CDLL(str(path)).certified_roots_tile_clusters
    except (AttributeError, OSError):
        return None
    f.argtypes = (*_native().argtypes, ct.c_int)
    f.restype = ct.c_int
    return f


def _guess(c):
    """Estimate a possible common cluster size. No factorization is assumed.

    For a circular Gaussian sample, the logarithms of paired quantile
    ratios on the magnitude scale are known up to an overall power.
    The intercept cancels, so the fit is independent of normalization.
    """
    n = len(c) - 1
    if n % 2 and n % 3:
        return 1
    size = 2048
    end = len(c) // size * size
    folded = c[:end].reshape(-1, size).sum(axis=0)
    folded[: len(c) - end] += c[end:]
    spectrum = np.abs(np.fft.fft(folded))
    # Exclude the two real-axis samples and redundant conjugate copies.
    band = spectrum[1 : size // 2] if c.dtype.kind == "f" else np.delete(spectrum, [0, size // 2])
    qs = np.array([0.1, 0.2, 0.4])
    sorted_bins = np.quantile(band, np.r_[qs, 1.0 - qs])
    if not (np.isfinite(sorted_bins).all() and np.min(sorted_bins) > 0):
        return 1
    gaps = np.log(sorted_bins[3:]) - np.log(sorted_bins[:3])
    expected = 0.5 * np.log(np.log(qs) / np.log1p(-qs))
    estimate = float(np.mean(gaps / expected))
    size = round(estimate)
    if 2 <= size <= 4 and n % size == 0 and abs(estimate - size) < 0.35:
        return size
    return 1


def _proposal(
    c, workers, automatic, cluster_size=1, *, sweep=False, compact=False, short_sweep=False,
    fill_gaps=False, fill_info=None,
):
    """c must already have been checked by select_roots._inputs."""
    n = len(c) - 1
    if fill_gaps and not short_sweep:
        raise ValueError("fill_gaps requires short_sweep")
    if short_sweep and (automatic or cluster_size != 1 or not sweep):
        raise ValueError("short sweep requires a single-root proposal")
    lower = 1024 if compact and sweep and not automatic and cluster_size == 1 else 4096
    if not lower <= n <= 2**20 or not c[0]:
        raise Retry("tile grid requires degree 4096 to 2^20 and nonzero endpoints")
    f = _native()
    if f is None:
        raise Retry("optional certified_roots_tiles library unavailable")
    workers = index(workers)
    if not 1 <= workers <= 64:
        raise ValueError("expected 1 to 64 CPU workers")
    # Inspect real components separately, even for finite complex inputs
    # whose absolute value would overflow. This screen is for speed only.
    parts = c.view(np.float64)
    peak = max(abs(float(parts.min())), abs(float(parts.max())))
    if automatic:

        def height(z):
            return max(abs(z.real), abs(z.imag))

        if min(height(c[0]), height(c[-1])) < peak * (2.0**-16) or np.count_nonzero(c) < n // 8:
            raise Retry("sparse or strongly scaled coefficients")
    exponent = frexp(peak)[1]
    shift = -exponent if abs(exponent) > 16 else 0
    if shift:
        # Both backward gauges are homogeneous. A bitwise round trip
        # excludes losing a coefficient to underflow during normalization.
        with np.errstate(under="ignore", over="ignore"):
            normalized = np.ldexp(parts, shift)
            recovered = np.ldexp(normalized, -shift)
        if not np.array_equal(recovered.view(np.uint64), parts.view(np.uint64)):
            raise Retry("tile normalization would lose coefficient bits")
        c = normalized.view(c.dtype)
    if automatic:
        cluster_size = _guess(c)
    if cluster_size > 1:
        if n % cluster_size:
            raise Retry("degree incompatible with grouping")
        f = _clusters()
        if f is None:
            raise Retry("optional cluster kernel unavailable")
    elif fill_gaps:
        f = _spare_sweep()
    elif sweep:
        f = _short_sweep() if short_sweep else _sweep()
        if f is None:
            raise Retry("optional sweep kernel unavailable")
    v = np.ascontiguousarray(c, dtype=np.complex128)
    z = np.empty(n + 2 if fill_gaps else n, dtype=np.complex128)
    counters = np.empty(9, dtype=np.uint64)
    params = (
        v.ctypes.data,
        n,
        z.ctypes.data,
        int(c.dtype.kind == "f"),
        workers,
        counters.ctypes.data,
    )
    if fill_gaps:
        count = f(*params, len(z))
    else:
        count = f(*params) if cluster_size == 1 else f(*params, cluster_size)
    if count == -1:
        raise MemoryError("allocation for baseline tiles")
    if count == -3 and n < 4096:
        raise Retry("compact sweep requires rebuilding the optional library")
    if count == -3:
        raise ArithmeticError("inconsistent native grid parameters")
    if fill_gaps and count >= 0 and fill_info is not None:
        fill_info.update(initial_count=count, filled=0, removed=0, completion_ms=0.0)
    # Ignore an invalid or truncated list before reading any candidates.
    if count < 0 or abs(count - n) > (2 if fill_gaps else 0):
        raise Retry("incomplete tile list")
    z = z[:count]
    if not np.isfinite(z).all():
        raise Retry("incomplete tile list")
    if count != n:
        from .moments import correct

        start = perf_counter_ns()
        z = correct(c, z)
        if count < n:
            code = _hint_polish()(
                v.ctypes.data, n, z[count:].ctypes.data, n - count, int(c.dtype.kind == "f")
            )
            if code != 0:
                raise Retry("unresolved moment proposal")
        if fill_info is not None:
            fill_info.update(
                filled=max(n-count, 0), removed=max(count-n, 0),
                completion_ms=(perf_counter_ns() - start) * 1e-6,
            )
    return z, tuple(map(int, counters)), c, shift, cluster_size


def _check(c, z, tol, workers, info, cluster_size):
    if cluster_size == 1 and len(c) - 1 >= 65536 and (c.dtype.kind == "f" or workers > 1):
        from .tight import interleaved

        check = interleaved(c, z, tol, workers, info)
        if check is not None:
            return check
    return _standard_check(c, z, tol, workers, info, cluster_size)


def _standard_check(c, z, tol, workers, info, cluster_size):
    # Only conclusive sufficient tests are needed. Never send a missed
    # proposal through a costly general audit before restarting the solver.
    if cluster_size > 1 and len(c) - 1 >= 2**17:
        from .tight import audit as tight_audit

        check = tight_audit(c, z, tol, workers, info)
        if check is not None:
            return check
    if workers > 1 or cluster_size > 1:
        from ..parallel import audit

        try:
            value = audit(c, z, tol, workers, info)
            if value is not None or cluster_size == 1:
                return value
        except (AttributeError, OSError):
            # Older installations may only have the single-thread product.
            pass
    return _verify_selected(c, z, None, tol)


def attempt(
    c,
    tol,
    workers,
    verification_workers,
    *,
    automatic=False,
    cluster_size=1,
    sweep=False,
    info=None,
):
    before = perf_counter_ns()
    if automatic and sweep and _sweep() is None:
        sweep = False
    z, counts, row, shift, cluster_size = _proposal(
        c, workers, automatic, cluster_size, sweep=sweep
    )
    sweep = sweep and cluster_size == 1
    middle = perf_counter_ns()
    return certify(
        row,
        z,
        tol,
        verification_workers,
        info,
        counts,
        shift,
        cluster_size,
        sweep,
        (middle - before) * 1e-6,
    )


def certify(
    row, z, tol, verification_workers, info, counts, shift, cluster_size, sweep, proposal_ms
):
    """Check an already generated list against the exact (possibly rescaled) row."""
    middle = perf_counter_ns()
    check = _check(row, z, tol, verification_workers, info, cluster_size)
    if check is None or not (
        check.verified and 0 <= check.normwise <= tol and 0 <= check.envelope <= tol
    ):
        raise Retry("inconclusive whole-product check")
    if info is not None:
        info.update(
            used="tiles",
            sweep=sweep,
            cluster_size=cluster_size,
            workers=counts[-1],
            proposal_ms=proposal_ms,
            certificate_ms=(perf_counter_ns() - middle) * 1e-6,
        )
    report = TileReport(*counts, shift, cluster_size, check, sweep)
    tag = (
        "tiles-sweep-"
        if sweep
        else "tiles-"
        if cluster_size == 1
        else f"tiles-group{cluster_size}-"
    )
    return FiveStageResult(z, check.normwise, check.envelope, "certified_roots", tag + check.order, report)
