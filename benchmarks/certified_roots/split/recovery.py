"""Deterministic endpoint choice, disk certificates and linear-space merging."""
from __future__ import annotations

from dataclasses import dataclass
import math

from flint import acb, arb, ctx

from dyadic_arithmetic import peak
from dyadic_restart import _integers
from five_stage import FiveStageResult
from .charts import Plan, charts, fixed, lift, plan
from .local import Retry, Stats, local_factors, precision_lock, two


@dataclass(frozen=True)
class Report:
    budget: Plan
    indices: tuple[int, int]
    stats: Stats


def _sample(f, r, step, stats, polish):
    """Enclose all protected critical values, plus the distinguished center."""
    dp = f.derivative()
    roots = local_factors(dp, r, step + r.bit_length() + 12, stats, accelerate=polish)
    keep = [z for z in roots if not z.abs_lower() > r]
    if any(not z.abs_upper() <= 2 * r for z in keep):
        raise Retry("ambiguous critical point outside the guard circle")
    values = [f[0]]
    if keep:
        values.extend(f.evaluate(keep, algorithm="fast"))
    for z in values:
        if not z.is_finite() or not (z - z.mid()).abs_upper() <= two(-step - 5):
            raise Retry("wide critical value enclosure")
        stats.samples += 1
        yield z.mid()


def _choose(row, high, work, orientation, stats, polish):
    step = work.steps[orientation]
    capacity = 1 << work.grid
    blocked = bytearray(capacity + 1)
    for chart in charts(row, (arb(0), high), work, stats):
        with ctx.extraprec(4 * work.degree * (work.exterior.bit_length() + 8)):
            samples = list(_sample(chart.f, work.exterior, step, stats, polish))
        for value in samples:
            # nearest integer to -Re(value)/delta, ties toward positive infinity
            j = (fixed(-value, step + 1)[0] + 1) // 2
            if 1 <= j <= capacity:
                blocked[j] = 1
    stats.shifts += 1
    return blocked.index(0, 1)


def _witnesses(chart, work, stats, polish):
    """Every retained center carries a strict one-root Rouche inequality.

    All approximation errors here use coefficient enclosures or the model
    remainder. A good local residual alone cannot authorize a return.
    """
    f = chart.f
    h = work.radius_bits
    r = two(-h)
    # On |v| <= 0.75 the ignored tail plus the coefficient errors cost
    # at most 2^-accuracy. The geometry leaves room for the whole disk.
    error = two(-work.accuracy)
    if f.degree() < 1:
        return
    roots = local_factors(f, 1, work.accuracy, stats, accelerate=polish)
    stats.candidates += len(roots)
    v = [lift(fixed(z, h + 12), h + 12) for z in roots if z.abs_lower() < arb("0.68")]
    v = [z for z in v if z.abs_upper() + r < arb("0.70")]
    if not v:
        return
    values = f.evaluate(v, algorithm="fast")
    slopes = f.derivative().evaluate(v, algorithm="fast")
    disk = acb(arb(0, r), arb(0, r))
    for x, a, b in zip(v, values, slopes):
        if not a.abs_upper() + error + two(work.w + 6 - 2 * h) < r * b.abs_lower():
            continue
        z = chart.point(x + disk)
        if not z.is_finite():
            continue
        yield z


def _collect(row, shifts, work, stats, polish):
    coords = []
    for reverse in (False, True):
        a = row[::-1] if reverse else row
        t = shifts[::-1] if reverse else shifts
        for chart in charts(a, t, work, stats):
            with ctx.extraprec(4 * work.degree * (work.exterior.bit_length() + 8)):
                boxes = list(_witnesses(chart, work, stats, polish))
            for box in boxes:
                if reverse:
                    if box.contains(0):
                        continue
                    box = 1 / box
                if not box.is_finite() or not box.abs_upper() < two(work.tau + 5):
                    continue
                x = fixed(box, work.radius_bits)
                if (box - lift(x, work.radius_bits)).abs_upper() <= two(-work.merge - 3):
                    coords.append(x)
                    stats.witnesses += 1
    return coords


def _radix(entries, n, width):
    """Stable base 2^k sort. Capacity <= 2 n, with a bounded number of passes."""
    k = max(1, n.bit_length() - 1)
    base = 1 << k
    for shift in range(0, width, k):
        count = [0] * base
        for key, _ in entries:
            count[(key >> shift) & (base - 1)] += 1
        pos = 0
        for j, x in enumerate(count):
            count[j] = pos
            pos += x
        out = [None] * len(entries)
        for item in entries:
            j = (item[0] >> shift) & (base - 1)
            out[count[j]] = item
            count[j] += 1
        entries = out
    return entries


def _merge(points, n, shift):
    """One representative per cell, only if it has no smaller adjacent key.

    False merges can only lose coverage. Two returned cells are separated
    by a full cell in at least one coordinate, even for irregular inputs.
    """
    if not points:
        return []
    size = max(2, max(peak(z).bit_length() for z in points) - shift + 3)
    base = 1 << size
    mask = base // 2
    rows = _radix(
        [(((x >> shift) + mask) * base + (y >> shift) + mask, (x, y)) for x, y in points],
        n,
        2 * size,
    )
    rows = [item for i, item in enumerate(rows) if not i or rows[i - 1][0] != item[0]]
    keep = bytearray([1]) * len(rows)
    for distance in (1, base - 1, base, base + 1):
        j = 0
        for i, (key, _) in enumerate(rows):
            prev = key - distance
            while j < i and rows[j][0] < prev:
                j += 1
            if rows[j][0] == prev:
                keep[i] = 0
    return [z for flag, (_, z) in zip(keep, rows) if flag]


def _attempt(row, offset, work, stats, *, select, polish):
    if select:
        j0 = _choose(row, arb(0), work, 0, stats, polish)
        j1 = _choose(row[::-1], arb((j0, -work.steps[0])), work, 1, stats, polish)
    else:
        j0 = j1 = 0
    shifts = tuple(arb((j, -e)) for j, e in zip((j0, j1), work.steps))
    candidates = _collect(row, shifts, work, stats, polish)
    points = _merge(candidates, work.n, work.radius_bits - work.merge)
    stats.duplicates += len(candidates) - len(points)
    if len(points) != work.n:
        raise Retry(f"counted {len(points)} distinct disks instead of {work.n}")
    roots = [acb(0)] * offset + [lift(x, work.radius_bits) for x in points]
    if not all(z.is_exact() and z.is_finite() for z in roots):
        raise Retry("inexact output")
    eps = math.ldexp(1.0, -work.bits) if work.bits <= 1074 else two(-work.bits)
    return FiveStageResult(roots, eps, eps, "local", "roots-split", Report(work, (j0, j1), stats))


def recover(a, bits, *, span=None, select=True, polish=True):
    """Request the new fallback directly on an already validated coefficient row.

    With select=True both parameter selectors always run. False permits a
    zero-shift attempt first. The numerical reference fails closed if an
    enclosure or root count is inconclusive.
    """
    row = list(map(complex, a))
    if (
        not 1 <= bits <= 1078
        or not row
        or not row[-1]
        or not all(math.isfinite(x) for z in row for x in (z.real, z.imag))
    ):
        raise ValueError("invalid polynomial or target")
    offset = next(i for i, z in enumerate(row) if z)
    if offset == len(row) - 1:
        return FiveStageResult([acb(0)] * offset, 0.0, 0.0, "local", "monomial", None)
    raw = _integers(row[offset:])
    tau = max(map(peak, raw)).bit_length() - min(peak(raw[0]), peak(raw[-1])).bit_length() + 3
    work = plan(len(raw) - 1, bits, tau, span=span)
    stats = Stats()
    base = work.accuracy + work.w
    prec = 4 * base + 128
    with precision_lock:
        for choose in [True] if select else [False, True]:
            for p in (prec, 4 * prec, 24 * prec):
                stats.max_bits = max(stats.max_bits, p)
                with ctx.workprec(p):
                    coeffs = [acb(x, y) for x, y in raw]
                    try:
                        return _attempt(coeffs, offset, work, stats, select=choose, polish=polish)
                    except Retry as exc:
                        last = exc
                        stats.retries += 1
                        if not choose:
                            break
    raise Retry(f"local recovery failed: {last}")
