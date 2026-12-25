"""Small interval experiment for the localized nested grid.

Normalize grids by their length, so acb.dft(samples) recovers coefficients.
A merge evaluates both implicit rows at the new nodes, then resets the balls
and pays for the reset in coefficient 2-norm. The finite solver uses an
ordinary final inverse and the two protected endpoint choices.
"""
from __future__ import annotations

import argparse
import csv
from dataclasses import dataclass
from math import prod
from pathlib import Path

import numpy as np
from flint import acb, arb, ctx

from . import carries, cauchy, checkpoints
from .balance import _row
from .charts import lift
from .local import precision_lock, two


@dataclass
class Grid:
    size: int
    samples: list
    reset: arb


@dataclass
class Result:
    grid: Grid
    defect: arb
    mesh: arb
    bound: arb
    merges: int
    leaves: int


def _reset(values, size, previous):
    """Unitary norm of the rounding error is <= length * max radius."""
    y = [z.mid() for z in values]
    r = arb(0)
    for z, w in zip(values, y, strict=True):
        r = r.max((z - w).abs_upper())
    if not r.is_finite():
        raise ArithmeticError("inconclusive grid")
    return Grid(size, y, (previous + len(y) * r).upper())


def _merge(a, b, bits):
    m = a.size + b.size
    nodes = [(acb(2 * i) / m).exp_pi_i() for i in range(m)]
    left, _ = cauchy.evaluate(a.samples, a.size - 1, nodes, bits=bits)
    right, _ = cauchy.evaluate(b.samples, b.size - 1, nodes, bits=bits)
    values = [(x + nodes[i * a.size % m] * y) / m for i, (x, y) in enumerate(zip(left, right))]
    return _reset(values, m, a.reset + b.reset)


def localized(data, axes=(4, 3), *, strip=24, bits=44, merge_bits=100):
    """Protect both ends exactly up to the paid mesh and resampling errors."""
    x = _row(data)
    m = prod(axes)
    n = len(x)
    if not 1 <= strip < n / 2 or not x[0] or not x[-1]:
        raise ValueError("need two nonzero endpoints and a nonempty interior")
    if bits < 4 or merge_bits < 16:
        raise ValueError("insufficient precision")
    prec = max(256, 3 * merge_bits, 2 * bits + 32)
    with precision_lock, ctx.workprec(prec):
        defect = arb(0)
        for a in axes:
            r, c = checkpoints._operator(a, bits, 2 * max(axes) - 1, prec)
            defect += (1 + defect) * r.max(c)
        grids = []
        mesh = arb(0)
        for start, end in ((0, strip), (strip, n - strip), (n - strip, n)):
            for i in range(start, end, m):
                row = x[i : min(i + m, end)]
                if start != strip:
                    raw = acb.dft([acb(complex(z)) for z in row], inverse=True)
                else:
                    g, _ = carries.transform(row, axes, bits=bits, nested=True, audit=True)
                    root = arb(m).sqrt()
                    mesh = mesh.max(4 * root * two(-g.fraction_bits))
                    raw = [lift(z, g.fraction_bits) / root for z in g.symbols()]
                grids.append(_reset(raw, len(row), arb(0)))
        count = len(grids)
        while len(grids) > 1:
            grids = [
                _merge(grids[i], grids[i + 1], merge_bits) if i + 1 < len(grids) else grids[i]
                for i in range(0, len(grids), 2)
            ]
        final = grids[0]
        small = abs(acb(complex(x[0]))).min(abs(acb(complex(x[-1]))))
        large = arb(0)
        for z in x:
            large = large.max(abs(acb(complex(z))))
        t = n.bit_length()
        mild = two((4 * t * (m - 1) + strip - 1) // strip)
        far = n * large * two(-4 * t) / small
        bound = defect * mild.max(far) + n * (mesh + final.reset) / small
        return Result(final, defect.upper(), mesh.upper(), bound.upper(), count - 1, count)


def audit(data, result, radii=(-16, -2, -0.25, 0, 0.25, 2, 16)):
    """Directly enclose all top-k ratios of the resulting dyadic grid."""
    x = _row(data)
    with precision_lock, ctx.workprec(384):
        approx = acb.dft(result.grid.samples)[: result.grid.size]
        error = []
        original = []
        for z, w in zip(x, approx, strict=True):
            v = acb(complex(z))
            error.append((w - v).abs_upper())
            original.append(v.abs_lower())
        largest = arb(0)
        for j in radii:
            radius = arb(j).exp()
            weights = [radius**i for i in range(len(x))]
            a = sorted(((v * w).lower() for v, w in zip(original, weights)), reverse=True)
            b = sorted(((v * w).upper() for v, w in zip(error, weights)), reverse=True)
            numerator = denominator = arb(0)
            for u, v in zip(a, b):
                numerator += v
                denominator += u
                largest = largest.max(numerator / denominator)
        if not largest < result.bound:
            raise ArithmeticError("sampled ratios exceed the all-scale bound")
        return largest.upper()


def solve(data, axes=(4, 3), *, strip=24, bits=56, merge_bits=100, target=34):
    """Finite reference including two endpoint selections and all disk witnesses.

    This finite implementation uses a full inverse on the last, small grid.
    """
    from uniform_roots import UniformResult
    from . import recovery
    from .charts import plan
    from .local import Retry, Stats, exponent

    if not 1 <= target <= 1020:
        raise ValueError("invalid accuracy in bits")
    x = _row(data)
    g = localized(x, axes, strip=strip, bits=bits, merge_bits=merge_bits)
    with precision_lock, ctx.workprec(256):
        if not g.bound <= two(-target - 2):
            raise Retry("grid exceeds the uniform budget")
        lo = min(abs(acb(complex(v))).lower() for v in (x[0], x[-1]))
        hi = max(abs(acb(complex(v))).upper() for v in x)
        # The row of the implicit polynomial is bounded by (1+U)*hi.
        tau = max(3, exponent((2 * hi / lo).upper()) + 3)
        work = plan(len(x) - 1, target + 2, tau)
        stats = Stats()
        for scale in (4, 16):
            precision = scale * (work.accuracy + work.w) + 128
            with ctx.workprec(precision):
                row = acb.dft(g.grid.samples)
                row[0], row[-1] = acb(complex(x[0])), acb(complex(x[-1]))
                stats.max_bits = max(stats.max_bits, precision)
                try:
                    r = recovery._attempt(row, 0, work, stats, select=True, polish=True)
                except Retry as exc:
                    stats.retries += 1
                    last = exc
                    continue
                eps = 2.0**-target
                return UniformResult(
                    r.roots,
                    eps,
                    eps,
                    "local",
                    "localized-inverse",
                    (g, r.report),
                    uniform=eps,
                    proof="localized",
                )
    raise Retry(f"could not cover localized grid: {last}")


def study(out):
    from time import perf_counter
    from ..proposed_audit import reconstruct

    with out.open("w", newline="") as file:
        writer = None
        for axes in ((2, 3), (4, 3)):
            width = prod(axes)
            for family in ("phase", "edge", "sparse", "middle"):
                n = 11 * width - 1
                x = np.random.default_rng(11 + width).choice([1, -1, 1j, -1j], n)
                if family == "edge":
                    x[0] = x[-1] = 2.0**-12
                if family == "sparse":
                    x[1:-1] = 0
                    x[n // 2] = 1j
                if family == "middle":
                    x[n // 2] = 2.0**20
                for bits in (32, 56):
                    target = 34 if bits == 56 else 16
                    started = perf_counter()
                    a = solve(x, axes, strip=4 * width, bits=bits, target=target)
                    elapsed = perf_counter() - started
                    r, report = a.report
                    norm, envelope, prec, sampled = reconstruct(x, a, True)
                    rec = dict(
                        family=family,
                        degree=n - 1,
                        width=width,
                        strip=4 * width,
                        bits=bits,
                        leaves=r.leaves,
                        merges=r.merges,
                        defect=float(r.defect),
                        mesh=float(r.mesh),
                        reset=float(r.grid.reset),
                        U=float(r.bound),
                        sampled=float(audit(x, r)),
                        target_bits=target,
                        seconds=elapsed,
                        shifts=report.stats.shifts,
                        U_list=a.uniform,
                        N=norm,
                        E=envelope,
                        check_bits=prec,
                        list_sampled=sampled,
                    )
                    if writer is None:
                        writer = csv.DictWriter(file, fieldnames=rec)
                        writer.writeheader()
                    writer.writerow(rec)
                    print(f"{family:8} {n - 1} {bits} {rec['U']:.3g} {rec['sampled']:.3g}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, required=True)
    study(ap.parse_args().out)
