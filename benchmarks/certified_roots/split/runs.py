"""One or two constant runs after removing an exact fourth-root modulation.

The auxiliary root at one is identified in the exact phase parameterization.
Deleting that slot requires no polynomial division with rounded coefficients.
"""
from dataclasses import dataclass
import math

import numpy as np
from flint import acb, arb, ctx

from five_stage import FiveStageResult
from . import energy, blocks, trinomial
from .charts import fixed, lift
from .local import exponent, precision_lock, Retry, two


@dataclass(frozen=True)
class RunReport:
    modulation: complex
    split: int
    dropped: int
    correction: int
    phase: trinomial.PhaseReport | None


def _identify(c):
    if len(c) < 2 or not c[0] or not c[1]:
        return None
    for z in (1, -1, 1j, -1j):
        # If the first two transitions are both wrong, there is no match.
        if len(c) >= 3 and c[1] != z * complex(c[0]) and c[2] != z * complex(c[1]):
            continue
        if not np.iscomplexobj(c) and type(z) is complex:
            continue
        jumps = np.flatnonzero(c[1:] != z * c[:-1])
        if len(jumps) == 0:
            return complex(z), 0, complex(c[0]), None
        if len(jumps) == 1:
            m = int(jumps[0]) + 1
            return complex(z), m, complex(c[0]), complex(c[m]) * complex(z).conjugate() ** (m % 4)
    return None


def _unit_slot(groups, a, b, c, n, m):
    # With two groups exactly one separation test can hold at z=1.
    skip = 0
    if len(groups) == 1 or (n - m) * b.abs_upper() < n * c.abs_lower():
        group = groups[0]
    elif m * b.abs_upper() < n * a.abs_lower():
        group = groups[1]
        skip = m
    else:
        raise Retry("unit root group unresolved")
    index = -group.n * group.anchor.imag / (2 * arb.pi())
    k = fixed(acb(index + arb("0.5")), 0)[0]
    if not abs(index - k) < arb("0.5"):
        raise Retry("unit phase not resolved")
    return skip + (k % group.n)


def _prepare(d, e, n, m, bits, margin):
    # Do not shift the middle coefficient independently. A phase adjustment
    # on the first run preserves the exact factor 1-X and both endpoint norms.
    for direction in (0, 1, -1):
        u = acb(0, direction * two(-bits - 28))
        c = d if not direction else d * (1 + u) / (1 - u)
        a = -e
        if direction:
            b = e - c
        else:
            x, y = blocks._units(complex(e))
            v, w = blocks._units(complex(d))
            b = lift((x - v, y - w), 1074)
        if not b.abs_lower() > 0:
            continue
        try:
            groups, _ = trinomial._groups(a, b, c, n, m, bits, strict=margin)
            j = _unit_slot(groups, a, b, c, n, m)
            return groups, direction, j
        except Retry:
            continue
    raise Retry("could not preserve the unit factor")


def _remove(points, slot, z):
    a, e = points.coords, points.scales
    a[slot], e[slot] = a[-1], e[-1]
    a, e = a[:-1], e[:-1]
    # Divide every point by z. The signs on both limbs change together.
    if z != 1:
        if isinstance(a, np.ndarray):
            if z == -1:
                a *= -1
            else:
                x = a[:, :2].copy()
                a[:, :2] = a[:, 2:]
                a[:, 2:] = x
                a[:, 2:] *= -1 if z == 1j else 1
                if z == -1j:
                    a[:, :2] *= -1
        elif z == -1:
            a = [(-x, -y) for x, y in a]
        elif z == 1j:
            a = [(y, -x) for x, y in a]
        else:
            a = [(-y, x) for x, y in a]
    return trinomial.PhasePoints(points.offset, a, e, points.p)


def attempt(c, bits, *, table=False, native=True):
    offset = 0 if c[0] else int(np.argmax(c != 0))
    c = c[offset:]
    result = _identify(c)
    if result is None:
        return None
    z, m, d, e = result
    n = len(c)
    t = n.bit_length()
    if not m:
        p = max(100, bits + energy.reserve(n) + 5 + (4 * (2 + 8 * t)).bit_length())
        coords, scales, _ = blocks._lift(
            [acb(1)], n, p, blocks._native() if native else None, table
        )
        powers = (
            np.full(n, scales[0], dtype=np.int32) if isinstance(coords, np.ndarray) else scales * n
        )
        points = trinomial.PhasePoints(offset, coords[0], powers, p)
        j, direction, report = 0, 0, None
    else:
        with precision_lock:
            x, y = acb(d), acb(e)
            margin = 2 * bits + 74 + abs(exponent(x.abs_upper()) - exponent(y.abs_upper()))
            for k in (1, 2, 4, 8):
                try:
                    with ctx.workprec(max(184 + bits + 4 * t, margin + 64 + 4 * t) * k):
                        groups, direction, j = _prepare(x, y, n, m, bits, margin)
                        answer = trinomial._solve(
                            (groups, bool(direction)),
                            n,
                            m,
                            offset,
                            bits,
                            table,
                            native,
                            margin + 17 if k >= 4 else 0,
                        )
                        points, report = answer.roots, answer.report
                        break
                except Retry:
                    if k == 8:
                        raise
    roots = _remove(points, j, z)
    if len(roots) != n + offset - 1:
        raise Retry("wrong two-run degree")
    eps = math.ldexp(1.0, -bits)
    return FiveStageResult(
        roots, eps, eps, "local", "roots-runs", RunReport(z, m, j, direction, report)
    )
