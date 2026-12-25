"""Experimental variant with a separately callable deterministic recovery.

Use solve(a) for dispatch. The optional "adaptive" mode tries disk and
whole-product certificates on the same list, then a shared cluster fit.
The latter can be requested separately with "cepstrum". Force "blocks" for proportional coefficients,
"phase" for trinomials, "runs" for constant runs, "bands" for two short
ends with a gap or periodic middle, "ring" for small interior terms at
arbitrary exponents, "continuation" for angular continuations of sparse rows
or their differences, "enclose" or "focus" for two-limb dense
refinement with disjoint disks, "sweep" or "tiles" for FFT-based proposals with the baseline
whole-product certificate, "powers" for repetition, "packets" for a local certificate from samples,
"balanced", "fold", "schur" or "characters" for angular rounding with local disks,
or "models" for local factorization.
Preserve result.dyadic_roots() for the original coefficient guarantees.
"""
from __future__ import annotations

from math import frexp
from operator import index
import os

from select_roots import _inputs
from ..unpaired import solve as _ordinary

__all__ = ["solve"]


def solve(
    a,
    tolerance=1.0e-10,
    *,
    backend="serial",
    workers=None,
    verification_workers=None,
    device=0,
    real=False,
    uniform=False,
    mode="auto",
    stride=None,
    span=None,
    table=False,
    polish=True,
    use_tiles=True,
    use_sweep=True,
    cluster_size=None,
    power=None,
    lag=None,
    angular_step=None,
    full_fit=False,
    edge_fit=False,
    compact=False,
    short_sweep=False,
    paired=False,
    fill_gaps=False,
    info=None,
):
    """Solve using the unpaired solver's two global backward bounds, with the original scale.

    The structured test accepts a positive result only after checking the
    supplied coefficients. The explicit model mode performs both selectors.
    The optional CPU/GPU controls apply to the ordinary finite-size front.
    Tile and sweep modes accept serial and CPU execution. Sweep uses
    fewer FFT cells and batches central searches on AVX-512. Auto uses
    sweep when available for simple proposals. Set use_sweep=False for
    the earlier grid. Grouped proposals always use that earlier grid.
    The optional enclose and focus modes refine a sweep with two-limb models
    and test disjointness and the global displacement budget. Focus uses
    a shifted Gaussian grid to share values across neighboring trials.
    Adaptive mode uses the same structured tests as auto, tries Focus on
    a dense sweep and reuses those proposals for a product certificate.
    A short cepstral fit goes first on strongly correlated inputs. Select
    full_fit=True to always start with tiles and use the full cluster
    search after a miss. Select edge_fit=True to use cyclic fitting,
    boundary repair and the stationary-factor disk check. All policies
    retain the original fallback. With "adaptive" or "focus", compact=True
    tries a smaller phase table and stores eligible coordinates in 16-byte
    dyadic records if the two error budgets permit. compact="sorted" instead
    permits reordering the points for smaller records. short_sweep=True tries
    32-term charts with a corrected starting point and the compact phase grid.
    It retains both limbs unless compact is also set. paired=True enables
    short_sweep and shares the first side grid between both orientations.
    Add fill_gaps=True
    to try correcting a count off by one or two via the first two power sums
    before the same disk checks. Adaptive retries ordinary
    checks on a miss. A missed proposal raises Retry in forced mode.
    Force a uniform cluster proposal with mode="tiles", cluster_size=2,
    3 or 4. Automatic selection treats grouping as a heuristic only.
    With mode="powers" propose a repeated list for a perfect power,
    optionally setting power=2 through 16. A positive solve certifies
    the returned list. Use powers.extract for exact factor recognition.
    Continuation mode accepts lag=0 for the original sparse row, lag=1 (default)
    for its first differences, or a positive lag dividing the degree.
    Specify angular_step to override the exact short-step search.
    Set use_tiles=False to reproduce the structured-only front end.
    Extended real or uniform contracts use the original solver. Set
    polish=False in model mode to disable all finite-size root proposals.
    """
    if compact not in (False, True, "sorted"):
        raise ValueError('compact must be False, True or "sorted"')
    short_sweep = short_sweep or paired
    if fill_gaps and not short_sweep:
        raise ValueError("fill_gaps requires short_sweep")
    if (compact or short_sweep) and mode not in ("focus", "adaptive"):
        raise ValueError("compact and short_sweep are options for adaptive or focus mode")
    if mode not in (
        "auto",
        "blocks",
        "phase",
        "runs",
        "bands",
        "ring",
        "continuation",
        "tiles",
        "sweep",
        "enclose",
        "focus",
        "powers",
        "packets",
        "balanced",
        "fold",
        "schur",
        "characters",
        "adaptive",
        "cepstrum",
        "models",
    ):
        raise ValueError("unknown split mode")
    if (lag is not None or angular_step is not None) and mode != "continuation":
        raise ValueError("lag and angular_step are controls for continuation mode")
    if power is not None:
        power = index(power)
        if mode != "powers" or not 2 <= power <= 16:
            raise ValueError("power requires powers mode and an integer from 2 to 16")
    if mode in ("packets", "balanced", "fold", "schur", "characters") and (
        table or backend != "serial"
    ):
        raise ValueError("packet mode is a serial experiment without structured tables")
    if mode == "powers" and (not use_tiles or table or backend == "gpu"):
        raise ValueError("power proposals require host tiles without structured tables")
    if cluster_size is not None:
        cluster_size = index(cluster_size)
        if mode != "tiles" or not 1 <= cluster_size <= 4:
            raise ValueError("cluster_size requires tile mode and an integer from 1 to 4")
    if edge_fit and (mode not in ("adaptive", "cepstrum") or full_fit):
        raise ValueError("edge_fit requires adaptive or cepstrum without full_fit")
    if full_fit and mode != "adaptive":
        raise ValueError("full_fit requires adaptive mode")
    if mode in ("adaptive", "cepstrum") and (
        not use_sweep or not use_tiles or table or backend == "gpu"
    ):
        raise ValueError("adaptive and cepstrum require host sweeps without structured tables")
    if mode in ("sweep", "enclose", "focus") and not use_sweep:
        raise ValueError("cannot force and disable the sweep together")
    if mode in ("tiles", "sweep", "enclose", "focus") and not use_tiles:
        raise ValueError("cannot force and disable tiles together")
    if mode in ("tiles", "sweep", "enclose", "focus") and (table or backend == "gpu"):
        raise ValueError("tile mode requires a host backend without structured tables")
    if (span is not None or not polish) and mode != "models":
        raise ValueError("span and polish are model-test controls")
    if span is not None:
        span = index(span)
    if (real or uniform) and (mode != "auto" or stride is not None or table):
        raise ValueError("explicit split modes require the default backward contract")
    if (mode not in ("auto", "blocks") and stride is not None) or (mode == "models" and table):
        raise ValueError("stride requires block lifting and table requires a structured input")
    if stride is not None and index(stride) < 2:
        raise ValueError("block width must be at least two")
    if backend not in ("serial", "cpu", "gpu"):
        raise ValueError("unknown backend")
    if backend == "serial" and (
        workers not in (None, 1) or verification_workers not in (None, 1) or device != 0
    ):
        raise ValueError("choose cpu or gpu for parallel execution")
    if any(v is not None and not 1 <= index(v) <= 64 for v in (workers, verification_workers)):
        raise ValueError("expected 1 to 64 CPU workers")
    if index(device) < 0 or (backend != "gpu" and device):
        raise ValueError("invalid device")
    if info is not None:
        info.update(
            requested=backend, used="serial", workers=1, verification_workers=1, grids=0, reason=""
        )
    n = len(a) - 1

    def ordinary():
        return _ordinary(
            a,
            tolerance,
            backend=backend,
            workers=workers,
            verification_workers=verification_workers,
            device=device,
            real=real,
            uniform=uniform,
            info=info,
        )

    if (
        real
        or uniform
        or (mode in ("auto", "adaptive") and n < 1024 and stride is None and not table)
    ):
        return ordinary()
    c, tol = _inputs(a, tolerance)
    bits = 1 - frexp(tol)[1]
    from .local import Retry

    def special(branch, module, message, **options):
        try:
            answer = module.attempt(c, bits, table=table, **options)
        except Retry:
            if mode == branch:
                raise
            return None
        if answer is None:
            if mode == branch:
                raise ValueError(message)
            return None
        if info is not None:
            info.update(used=branch)
            for attr in ("stride", "boxes", "split", "period"):
                if hasattr(answer.report, attr):
                    info[attr] = getattr(answer.report, attr)
        return answer

    if mode in ("packets", "balanced", "fold", "schur", "characters"):
        from . import windowed

        answer = windowed.solve(
            c,
            tol,
            balanced=mode == "balanced",
            folded=mode == "fold",
            schur=mode == "schur",
            characters=mode == "characters",
        )
        if info is not None:
            info.update(used=mode)
        return answer

    auto = mode in ("auto", "adaptive") and stride is None
    phase_limit = 65536 if backend == "serial" else 2**20
    if mode == "continuation" or (
        auto and n + 1 >= max(2**17, phase_limit) and bits <= 36 and not table
    ):
        from . import arcs

        if mode == "continuation" or (arcs._native() and arcs._native_series()):
            difference = 1 if lag is None else lag
            if auto:
                difference = int((c[:128] != 0).sum() >= 64)
            answer = special(
                "continuation",
                arcs,
                "row outside the angular continuation budget",
                lag=difference,
                step=angular_step,
                limit=n // 60 if auto else None,
            )
            if answer is not None:
                return answer
    if mode in ("auto", "adaptive", "blocks"):
        from . import blocks

        answer = special(
            "blocks", blocks, "expected proportional blocks or a composition", stride=stride
        )
        if answer is not None:
            return answer

    # Fixed crossover sizes protect ordinary small and parallel solves.
    if mode == "phase" or (auto and n >= phase_limit):
        from . import trinomial

        answer = special("phase", trinomial, "expected exactly three nonzero coefficients")
        if answer is not None:
            return answer
    if mode == "runs" or (auto and n >= phase_limit):
        from . import runs

        answer = special("runs", runs, "expected one or two runs with optional modulation")
        if answer is not None:
            return answer
    if mode == "bands" or (auto and n >= max(2**17, phase_limit)):
        from . import bands

        # Small degrees rarely pay for very wide short-polynomial solves.
        limit = 128 if mode == "bands" else min(128, n // (2**15))
        answer = special("bands", bands, "expected a gap or periodic middle", limit=limit)
        if answer is not None:
            return answer
    if mode == "ring" or (auto and n >= phase_limit):
        from . import ring

        # Keep interpreted loops out of ordinary calls at finite sizes.
        if mode == "ring" or (bits <= 36 and not table and ring._native()):
            answer = special(
                "ring",
                ring,
                "expected a polygon with small interior terms",
                limit=None if mode == "ring" else 16,
            )
            if answer is not None:
                return answer
    # At moderate degrees the FFT proposals are most useful in parallel.
    # Above the native cap the asymptotic model recovery remains separate.
    team = (
        1
        if backend == "serial"
        else (min(6, os.cpu_count() or 1) if workers is None else index(workers))
    )
    if mode == "cepstrum":
        from . import cepstrum

        checks = team if verification_workers is None else index(verification_workers)
        if edge_fit:
            from . import edge

            return edge.attempt(c, tol, team, checks, info)
        return cepstrum.attempt(c, tol, team, checks, info)
    if mode == "adaptive" and 1024 <= n <= 2**20:
        from . import adaptive

        checks = team if verification_workers is None else index(verification_workers)
        try:
            return adaptive.attempt(
                c, tol, team, checks, info, full=full_fit, edge_fit=edge_fit, compact=compact,
                short_sweep=short_sweep, fill_gaps=fill_gaps, paired=paired,
            )
        except Retry as exc:
            answer = ordinary()
            if info is not None:
                info["adaptive_decline"] = str(exc)
            return answer
    if mode in ("enclose", "focus"):
        from . import enclose

        checks = team if verification_workers is None else index(verification_workers)
        if compact or short_sweep:
            from . import compact as compact_solver

            return compact_solver.attempt(
                c, tol, team, checks, info, sorted_points=compact == "sorted",
                short_sweep=short_sweep, fill_gaps=fill_gaps, paired=paired, store=bool(compact),
            )
        return enclose.attempt(c, tol, team, checks, info, focus=mode == "focus")
    if mode == "powers":
        from . import digits

        checks = team if verification_workers is None else index(verification_workers)
        return digits.attempt(c, tol, team, checks, power or 2, info)
    tile_limit = 2**16 if team == 1 else 2**14
    if mode in ("tiles", "sweep") or (
        auto
        and use_tiles
        and not table
        and backend != "gpu"
        and tile_limit <= n <= 2**20
        and tol > max(3e-14, 3e-17 * n)
    ):
        from . import tiles

        checks = team if verification_workers is None else index(verification_workers)
        try:
            return tiles.attempt(
                c,
                tol,
                team,
                checks,
                automatic=auto,
                cluster_size=cluster_size or 1,
                sweep=mode == "sweep" or (auto and use_sweep),
                info=info,
            )
        except Retry as exc:
            if mode in ("tiles", "sweep"):
                raise
            answer = ordinary()
            if info is not None:
                info["tile_decline"] = str(exc)
            return answer
    if mode in ("auto", "adaptive") and n <= 2**22:
        return ordinary()
    from .recovery import recover

    try:
        answer = recover(c, bits, span=span, select=(mode == "models"), polish=polish)
    except Retry as exc:
        if mode == "models":
            raise
        answer = ordinary()
        if info is not None:
            info.update(reason=f"model recovery declined: {exc}")
        return answer
    if info is not None:
        info.update(used="models")
    return answer
