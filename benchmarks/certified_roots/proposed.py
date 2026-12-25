"""One certified root list for all scales and all symmetric norms.

Ascending binary64 coefficients. Preserve the returned dyadic coordinates,
including low limbs and exponents.
"""
from __future__ import annotations

from dataclasses import replace
from math import frexp, inf, ldexp, nextafter
from operator import index

import numpy as np

from dyadic_solver import _NATIVE_LIMIT, _request_adjacent
from select_roots import _inputs, solve_select
from uniform_roots import UniformResult, _extend, _hull_factor, _upper

_LIMIT = 1 << 20


def _ratio(values, ceiling, cap):
    """Sufficient integer multiplier from dyadic partial sums, one direction."""
    size = len(values)
    # At a cut l, the mass through l also lower-bounds the mass through
    # k=l,...,min(2*l-1,size). The first length is one.
    starts = [0] + [1 << j for j in range((size - 1).bit_length())]
    parts = np.add.reduceat(values, starts)
    mass, factor = 0, 1
    for j, weight in enumerate(parts):
        mass += int(weight)
        if not mass:
            return cap
        stop = min((2 << j) - 1, size)
        factor = max(factor, (ceiling * stop + mass - 1) // mass)
        if factor >= cap:
            return cap
    return factor


def _factor(c):
    """Transfer a pointwise envelope bound to all top-k sums in two scans."""
    n = len(c) - 1
    if n < 2:
        return 1
    if n > _LIMIT or not c[0]:
        return n
    x = np.abs(c.real)
    if c.dtype.kind == "c":
        np.maximum(x, np.abs(c.imag), out=x)
    peak = float(x.max())
    shift = 30 - frexp(peak)[1]
    # A common power-of-two scaling leaves every ratio unchanged.
    # Underflow here can only affect terms with integer part zero.
    with np.errstate(under="ignore"):
        if -1022 <= shift <= 1023:
            x *= ldexp(1.0, shift)
        else:
            np.ldexp(x, shift, out=x)
    np.floor(x, out=x)
    # All partial sums are exact binary64 integers below 2^51.
    top = int(x.max()) + 1
    if c.dtype.kind == "c":
        top = (3 * top + 1) // 2  # sqrt(2) < 3/2
    f = _ratio(x, top, n)
    return n if f == n else max(f, _ratio(x[::-1], top, n))


def transfer_factor(a):
    """K with uniform error <= K times the envelope error, fixed leading term."""
    return _factor(_inputs(a, 0.5)[0])


def _disk_bound(result):
    # The paired kernel budgets 2(n+1)||e||_2 with outward slack.
    # For D <= 1/64 the simultaneous top-k estimate is bounded by 3D/8.
    d = result.envelope
    if d <= 2.0**-6:
        bound = nextafter(0.375 * d, inf)
        if bound < d:
            return replace(
                result, normwise=bound, envelope=bound, relative=result.report.max_radius
            )
    return result


def _anchor(z):
    """A lower log-height in units of 1/32 bit, using only integers."""
    x = max(abs(float(z.real)), abs(float(z.imag)))
    m, d = x.as_integer_ratio()
    return (m**32).bit_length() - 1 - 32 * (d.bit_length() - 1)


def _transport(c, rows, tol):
    """Prove all top-k sums with two weights per coefficient.

    The floating hull merely chooses chords. Endpoints, row caps and column
    loads use integer inequalities, even across thousands of binary places.
    """
    from verify_roots import _hull

    knots = _hull(c)
    if not knots or knots[0] != 0 or knots[-1] != len(c) - 1 or rows.upper[-1] != 0:
        return inf
    bits = min(1074, 37 - frexp(tol)[1])
    # A certified upper costs fewer than 2^38 units. Stop early on larger
    # charges and keep the final conversion to binary64 exact.
    peak = carry = 0
    h = _anchor(c[0])
    for l, r in zip(knots, knots[1:]):
        g = _anchor(c[r])
        span = r - l
        left = right = 0
        for j in range(l, r):
            q = float(rows.upper[j])
            if not 0 <= q < inf:
                return inf
            # 2^(s + t/32) <= 2^s (1 + t/32) by convexity.
            chord = ((r - j) * h + (j - l) * g) // span
            s, t = divmod(32 * int(rows.floors[j]) - chord, 32)
            num, den = q.as_integer_ratio()
            num *= 32 + t
            power = bits + s - 5
            if power >= 0:
                num <<= power
            else:
                den <<= -power
            cost = (num + den - 1) // den
            peak = max(peak, cost)
            if peak >= 1 << 38:
                return inf
            left += cost * (r - j)
            right += cost * (j - l)
        peak = max(peak, carry + (left + span - 1) // span)
        carry = (right + span - 1) // span
        h = g
    peak = max(peak, carry)
    return ldexp(float(peak), -bits) if peak < 1 << 38 else inf


def _promote(c, result, tol):
    if result.detail == "roots-paired":
        tight = _disk_bound(result)
        if tight is not result:
            return replace(_extend(tight, None, tight.envelope), proof="disks")
    # The leading error is zero. This crude shortcut covers many small rows.
    k = len(c) - 1
    if _upper(result.envelope, k) <= tol:
        proof = "degree"
    else:
        k = _factor(c)
        proof = "partial-sums"
        if _upper(result.envelope, k) > tol:
            k = _hull_factor(c)
            proof = "hull"
    bound = _upper(result.envelope, k)
    if bound > tol:
        if result.method == "accelerated" and result.detail.startswith("packed-") and result.exponents is None:
            adjacent = getattr(result.report, "adjacent", inf)
            if 0 <= adjacent <= tol:
                return replace(_extend(result, None, adjacent), proof="adjacent")
        if len(c) <= 8193 and c[0] and type(result.roots) is np.ndarray:
            from uniform_rows import row_certificate

            rows = row_certificate(c, result.roots, exponents=result.exponents)
            if rows is not None:
                if rows.bound <= tol:
                    return replace(_extend(result, None, rows.bound), proof="rows")
                scaled = _transport(c, rows, tol)
                if scaled <= tol:
                    return replace(_extend(result, None, scaled), proof="transport")
        return None
    return replace(_extend(result, k, bound), proof=proof)


def _terminal(c, tol):
    """Select the multiscale integer schedule without finite optional attempts."""
    from dyadic_restart import solve_integer

    raw = solve_integer(
        c, 1 - frexp(tol)[1], disks=False, cover=False, native_cells="words-python", bitwise=True
    )
    return UniformResult(
        raw.roots,
        raw.bound,
        raw.bound,
        "local",
        raw.method,
        raw.stats,
        uniform=raw.bound,
        proof="relative",
    )


def _gap(c, tol):
    """Look for short blocks separated by one large exact gap."""
    n = len(c) - 1
    if not c[0] or c[n // 2] or c[n // 3] or c[2 * n // 3]:
        return None
    # Limit discovery to two short edge blocks. The verified lift
    # independently checks every input position and both base solves.
    end = n - 63
    if np.any(c[64:end]):
        return None
    stride = end + int(np.argmax(c[end:] != 0))
    bits = 1 - frexp(tol)[1] + (n - 1).bit_length()
    if bits > 1074:
        return None
    from .split import blocks
    from .split.local import Retry

    try:
        r = blocks.attempt(c, bits, stride=stride)
    except Retry:
        return None
    return None if r is None else _promote(c, r, tol)


def solve(a, tolerance=1e-10, *, workers=1, info=None, adjacent=True):
    """Solve with deterministic weak majorization at every positive radius.

    The output has .uniform, .normwise, .envelope, .proof and .dyadic_roots().
    workers is the requested CPU team for the parallel attempts. Recovery
    may be serial. Set adjacent=False to replay the pre-adjacency schedule.
    Older native builds automatically retain that schedule.
    """
    team = index(workers)
    if not 1 <= team <= 64:
        raise ValueError("expected 1..64 CPU workers")
    n = len(a) - 1
    if info is not None:
        info.update(route="uniform", candidate="", upgraded=False)
    if n < 1024:
        return solve_select(a, tolerance, uniform=True)
    c, tol = _inputs(a, tolerance)
    if n > _NATIVE_LIMIT:
        if info is not None:
            info["route"] = "integer"
        return _terminal(c, tol)
    lifted = _gap(c, tol)
    if lifted is not None:
        if info is not None:
            info.update(route="gap", candidate=lifted.detail, upgraded=True)
        return lifted
    if n < 4096 or n > _LIMIT:
        # Above the paired grid cap retain the legacy uniform attempts.
        return solve_select(c, tol, uniform=True)
    from .split import solve as trial

    meta = {}
    token = _request_adjacent.set(adjacent)
    try:
        result = trial(
            c,
            tol,
            mode="adaptive",
            edge_fit=True,
            paired=True,
            fill_gaps=True,
            backend="cpu" if team > 1 else "serial",
            workers=team,
            info=meta,
        )
    finally:
        _request_adjacent.reset(token)
    if result.detail == "roots-block":
        # The public lifting result reports its entire allowance. Ask for
        # enough precision on the compressed factors for all k at once.
        from .split import blocks
        from .split.local import Retry

        bits = 1 - frexp(tol)[1] + (n - 1).bit_length()
        if bits <= 1074:
            try:
                lifted = blocks.attempt(c, bits, stride=result.report.stride)
            except Retry:
                lifted = None
            if lifted is not None:
                result = lifted
    answer = _promote(c, result, tol)
    if info is not None:
        info.update(
            candidate=result.detail,
            upgraded=answer is not None,
            route=meta.get("used", result.detail) if answer is not None else "uniform",
        )
    if answer is not None:
        return answer
    return solve_select(c, tol, uniform=True)
