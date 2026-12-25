"""Fast proposals from the low bits of powers of sign polynomials.

The digit decoder is a heuristic on binary64 inputs. Only an independent
whole-product certificate can approve its repeated roots. For an exact
factorization of binary64 data use powers.extract instead.
"""
from __future__ import annotations

from dataclasses import dataclass
from math import comb
from time import perf_counter_ns

import numpy as np

from five_stage import FiveStageResult
from . import tiles
from .local import Retry


@dataclass(frozen=True)
class PowerReport:
    exponent: int
    method: str
    workers: int
    product: object


def _signs(digits, m):
    # Multiply over F2 by (1+X)^(m-1), then invert the extra Frobenius
    # term in rows of the implicit binary tree. index zero has known sign.
    j = 1
    while j < m:
        if j & (m - 1):
            digits[j:] ^= digits[:-j]
        j *= 2
    digits[0] = 0
    if m % 2 == 0:
        j = 2
        while j < len(digits):
            row = digits[j : 2 * j]
            row[::2] ^= digits[j // 2 : j // 2 + len(row[::2])]
            row[1::2] ^= digits[j // 2 : j // 2 + len(row[1::2])]
            j *= 2
    return 1.0 - 2.0 * digits


def _real(x, m):
    """Recover normalized +/-1 coefficients from P/P(0)."""
    if abs(x[1]) != m or abs(x[-1]) != 1:
        return None
    d = (len(x) - 1) // m
    v = x[: d + 1]
    if not (np.abs(v) <= 2.0**53).all() or not np.array_equal(v, np.trunc(v)):
        return None
    bits = (m & -m).bit_length()
    w = v.astype(np.int64)
    if m == 2:
        w -= np.arange(1, d + 2, dtype=np.int64)
    else:
        # [X^k] (1-X)^(-m) is periodic modulo 2^(bits+1).
        period = 1 << (bits + (m - 1).bit_length())
        mask = (2 << bits) - 1
        base = np.array([comb(k + m - 1, m - 1) & mask for k in range(min(period, d + 1))])
        w -= np.resize(base, d + 1)
    if np.any(w & ((1 << bits) - 1)):
        return None
    return _signs(((w >> bits) & 1).astype(np.uint8), m)


def _gaussian(x):
    """A normalized factor with coefficients in {1,-1,i,-i}."""
    if abs(x[1]) != 2 or abs(x[-1]) != 1 or x[-1].imag:
        return None
    d = len(x) // 2
    if not (np.abs(x) <= d + 1).all():
        return None
    a = x.real + x.imag
    if not np.array_equal(a, np.trunc(a)):
        return None
    low = a.astype(np.int64)
    low[: d + 1] -= np.arange(1, d + 2)
    low[d + 1 :] -= np.arange(d, 0, -1)
    if np.any(low & 1):
        return None
    axes = ((low[::2] >> 1) & 1).astype(np.float64)
    # Only the two lowest bits of this square are needed.
    # A rounding error can spoil the guess but cannot authorize a list.
    # At a power-of-two degree the top term wraps to coefficient 0.
    # B[0] is zero by normalization, so its true square at 0 is known.
    size = 1 << (2 * d - 1).bit_length()
    y = np.fft.rfft(axes, n=size)
    y *= y
    bc = np.rint(np.fft.irfft(y)[: d + 1]).astype(np.int64)
    bc[0] = 0
    w = low[: d + 1] + 2 * bc
    if np.any(w & 3):
        return None
    signs = _signs(((w >> 2) & 1).astype(np.uint8), 2)
    return signs * np.where(axes, 1j, 1.0)


def decode(c, m):
    if not c[0] or (len(c) - 1) % m or len(c) <= m:
        return None
    with np.errstate(all="ignore"):
        if np.isrealobj(c):
            return _real(c if c[0] == 1 else c / c[0], m)
        if c[0].imag == 0:
            x = c / c[0].real
        elif c[0].real == 0:
            x = (-1j * c) / c[0].imag
        else:
            x = c / c[0]
        if not np.isfinite(x).all():
            return None
        if not np.any(x.imag):
            return _real(x.real, m)
        if m == 2:
            return _gaussian(x)
    return None


def _factor(c, m):
    h = decode(c, m)
    if h is not None:
        return h, "digits"
    from .powers import extract

    f = extract(c, m)
    if not f:
        raise Retry("no exact factor for the requested exponent")
    peak = max(abs(v).bit_length() for pair in f.factor for v in pair)
    scale = 1 << peak
    h = np.array([complex(a / scale, b / scale) for a, b in f.factor])
    if not h[0] or not h[-1]:
        raise Retry("could not represent factor endpoints")
    return h if np.any(h.imag) else h.real.copy(), f.method


def attempt(c, tol, workers, checks, m, info):
    if not c[0] or (len(c) - 1) % m or len(c) - 1 > 2**20:
        raise Retry("power proposals require compatible degree <= 2^20 and nonzero endpoints")
    start = perf_counter_ns()
    q, method = _factor(c, m)
    middle = perf_counter_ns()
    if len(q) > 4096:
        roots, counters, *_ = tiles._proposal(q, workers, False, 1)
        used = counters[-1]
    else:
        from ..unpaired import solve as baseline

        sub = baseline(q, tol)
        if sub.exponents is not None or type(sub.roots) is not np.ndarray:
            raise Retry("expected a binary64 factor proposal")
        roots = sub.roots
        used = 1
    z = np.tile(np.asarray(roots, dtype=np.complex128), m)
    if z.shape != (len(c) - 1,) or not np.isfinite(z).all():
        raise Retry("invalid factor proposal")
    before_check = perf_counter_ns()
    check = tiles._check(c, z, tol, checks, info, m)
    if check is None or not (
        check.verified and 0 <= check.normwise <= tol and 0 <= check.envelope <= tol
    ):
        raise Retry("inconclusive power product check")
    if info is not None:
        info.update(
            used="powers",
            power=m,
            workers=used,
            factor_method=method,
            factor_ms=(middle - start) * 1e-6,
            proposal_ms=(before_check - middle) * 1e-6,
            certificate_ms=(perf_counter_ns() - before_check) * 1e-6,
        )
    return FiveStageResult(
        z,
        check.normwise,
        check.envelope,
        "certified_roots",
        f"power{m}-{method}-" + check.order,
        PowerReport(m, method, used, check),
    )
