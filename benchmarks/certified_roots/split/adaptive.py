"""Bounded attempts for the optional adaptive solver.

Each acceptance has an independent deterministic backward certificate.
The caller owns the complete recovery for any remaining case.
"""
from time import perf_counter_ns

import numpy as np

from . import enclose, tiles
from .local import Retry


def _colored(c):
    """Are nearby coefficients correlated enough to try the short fit first?

    This statistic has no impact on the acceptance conditions. Limit the
    probe size so a long ordinary solve need not multiply the whole row.
    """
    if len(c) < 4608:
        v = c[:4096]
    else:
        # Spread the probe over the entire row. A short initial segment
        # of a chirp can be highly correlated even when the whole row is not.
        step = len(c) // 8
        v = c[: 8 * step].reshape(8, step)[:, :512].ravel()
    parts = v.view(float)
    peak = max(abs(float(parts.min())), abs(float(parts.max())))
    if not peak:
        return False
    height = int(np.frexp(peak)[1])
    if abs(height) > 64:
        with np.errstate(under="ignore"):
            v = np.ldexp(parts, -height).view(c.dtype)
    with np.errstate(under="ignore"):
        cut = 0.50 * np.vdot(v, v).real
        return any(abs(np.vdot(v[i:], v[:-i])) > cut for i in (1, 2, 3))


def attempt(
    c, tol, workers, checks, info, *, full=False, edge_fit=False, compact=False,
    short_sweep=False, fill_gaps=False, paired=False,
):
    n = len(c) - 1
    if not 1024 <= n <= 2**20 or not c[0]:
        raise Retry("degree or endpoints outside adaptive dense search")
    if tiles._sweep() is None:
        raise Retry("build the optional sweep library first")

    from . import cepstrum

    def fit():
        if edge_fit:
            from . import edge

            return edge.attempt(c, tol, workers, checks, info)
        return cepstrum.attempt(c, tol, workers, checks, info, short=not full)

    quick = not full and n >= 4096 and cepstrum._native() is not None
    if quick and _colored(c) and np.count_nonzero(c) >= n // 8:
        if info is not None:
            info["fit_first"] = True
        return fit()

    # Do not reject small endpoints here. They can still pass the product test.
    # Work on a normalized copy for the spectral heuristic only.
    parts = c.view(float)
    peak = max(abs(float(parts.min())), abs(float(parts.max())))
    group = 1
    if n >= 4096 and (n % 2 == 0 or n % 3 == 0):
        with np.errstate(under="ignore", over="ignore", invalid="ignore"):
            height = np.frexp(peak)[1]
            probe = np.ldexp(parts, -int(height)).view(c.dtype) if abs(height) > 64 else c
            group = tiles._guess(probe)

    if group > 1:
        try:
            return tiles.attempt(c, tol, workers, checks, cluster_size=group, info=info)
        except Retry as exc:
            if info is not None:
                info["group_decline"] = str(exc)

    if short_sweep and n >= 4096:
        from . import compact as compact_solver

        try:
            return compact_solver.attempt(
                c, tol, workers, checks, info, sorted_points=compact == "sorted",
                short_sweep=True, store=bool(compact), fill_gaps=fill_gaps, paired=paired,
            )
        except Retry as exc:
            if info is not None:
                info["short_sweep_decline"] = str(exc)

    start = perf_counter_ns()
    try:
        z, counts, row, shift, _ = tiles._proposal(c, workers, False, sweep=True, compact=True)
        elapsed = (perf_counter_ns() - start) * 1e-6
        if compact and n >= 4096:
            from . import compact as compact_solver

            try:
                return compact_solver.certify(
                    c, z, tol, checks, counts, info, elapsed, sorted_points=compact == "sorted"
                )
            except Retry as exc:
                if info is not None:
                    info["compact_decline"] = str(exc)
        if n >= 4096 and enclose._native(True) is not None:
            try:
                return enclose.certify(c, z, tol, checks, counts, info, elapsed, focus=True)
            except Retry as exc:
                if info is not None:
                    info["disk_decline"] = str(exc)
        return tiles.certify(row, z, tol, checks, info, counts, shift, 1, True, elapsed)
    except Retry as exc:
        if info is not None:
            info["sweep_decline"] = str(exc)
        if n < 4096 or np.count_nonzero(c) < n // 8:
            raise

    return fit()
