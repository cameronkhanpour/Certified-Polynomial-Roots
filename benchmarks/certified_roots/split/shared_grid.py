"""Share a physical Fourier grid between disjoint translated tapers.

Only the coefficient support enters the plan. A translation by a quarter
of the period acts by exact sign changes and swaps on a dyadic sample.
There is no division by a window and no materialized inverse in the
retained-record interface.
"""
from dataclasses import dataclass
from math import prod

from . import cyclic_four, packets


@dataclass
class Counts:
    logical: int = 0
    grids: int = 0
    turns: int = 0
    separate_quartets: int = 0
    separate_samples: int = 0
    separate_tensors: int = 0
    largest_group: int = 0
    pilot_ms: float = 0.0
    pilot_ok: bool = False


def _parts(window, shift, m):
    """One or two half-open intervals on the circle, including both skirts."""
    size = window.length + 2 * window.h
    if size > m:
        raise ValueError("grid shorter than support")
    a = (window.left + shift) % m
    end = a + size
    return ((a, end),) if end <= m else ((a, m), (0, end - m))


def plan(windows, grid=cyclic_four.axes_for):
    """Greedy insertion on equal grids, longest support first.

    At most eight logical windows per grid. Group sizes and the number
    of possible quarter turns are bounded independently of the degree.
    """
    bins = {}
    for i, w in enumerate(windows):
        axes = grid(w.length)
        m = prod(axes)
        if m < 4 or m % 4 or 4 * (w.length + 2 * w.h) > m:
            raise ValueError("need a support of length at most one quarter")
        bins.setdefault(axes, []).append((i, w))
    for axes, members in bins.items():
        m = prod(axes)
        groups = []
        for i, w in sorted(members, key=lambda u: -(u[1].length + 2*u[1].h)):
            for used, slots in groups:
                if len(slots) >= 8:
                    continue
                for turn in range(4):
                    pieces = _parts(w, turn * (m // 4), m)
                    if all(b <= x or y <= a for a, b in pieces for x, y in used):
                        used.extend(pieces)
                        slots.append((i, w, turn))
                        break
                else:
                    continue
                break
            else:
                groups.append((list(_parts(w, 0, m)), [(i, w, 0)]))
        for _, slots in groups:
            yield axes, slots


def rotate(z, t):
    """Multiply by i^(-t), exactly."""
    x, y = z
    return ((x, y), (y, -x), (-x, -y), (-y, x))[t % 4]


def encode(row, groups, exponent, rnd, engine, counts, grid):
    """Called by packets.encode after its normalization and layout checks."""
    windows = [w for part, _ in groups for w in part]
    bands = [None] * len(windows)
    real = not row.imag.any()
    for axes, slots in plan(windows, grid):
        m = prod(axes)
        data = [packets.ZERO] * m
        counts.logical += len(slots)
        counts.grids += 1
        counts.largest_group = max(counts.largest_group, len(slots))
        if len(axes) == 1:
            counts.separate_quartets += len(slots) * (m // 4) * cyclic_four._depth(m)
        counts.separate_samples += len(slots) * m
        for _, w, turn in slots:
            shift = turn * (m // 4)
            rnd.begin(w.length)
            for k in range(w.start, w.start + w.length):
                data[(k + shift) % m] = packets.snap(row[k], exponent, rnd)
        before = getattr(engine.counts, "tensors", 0)
        raw = tuple(engine(data, axes, rnd))
        if len(axes) > 1:
            calls = engine.counts.tensors - before
            counts.separate_tensors += len(slots) * (calls // engine.passes) * 6
        if len(raw) != m:
            raise ArithmeticError("wrong spectrum size")
        if real:
            # Orthogonal projection once in the physical grid. Projection
            # commutes with all four rotations of a real coefficient row.
            raw = tuple((a + raw[-j][0], b - raw[-j][1]) for j, (a, b) in enumerate(raw))
        peak = max(x*x + y*y for x, y in raw)
        views = {0: raw}
        for i, w, turn in slots:
            if turn not in views:
                views[turn] = tuple(rotate(z, j * turn) for j, z in enumerate(raw))
            counts.turns += int(turn != 0)
            bands[i] = packets.Band(
                w, axes, views[turn], exponent + int(real), peak, real,
                common=raw, offset=turn * (m // 4),
            )
    return bands
