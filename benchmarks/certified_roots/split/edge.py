"""Cluster fitting by cyclic convolution and two short boundary solves.

Center detection and fitting are untrusted. The same full product as in
the adaptive solver is checked against the original coefficients. An alternative
certificate leaves the fitted linear factors stationary during refinement.
"""
from __future__ import annotations

import ctypes as ct
from dataclasses import dataclass
from functools import lru_cache
from math import ceil, log2
from operator import index
from pathlib import Path
from time import perf_counter_ns

import numpy as np

from five_stage import FiveStageResult
from recovery import LIBEXT
from . import cepstrum, enclose, tiles
from .local import Retry

_WIDTH = 4096
_JETS = 40
_MAX_SEEDS = 10
_RADII = (0.625, 0.747, 0.832, 0.89, 0.93, 0.957, 0.974, 0.984, 0.99)
_HOME = Path(__file__).resolve().parents[3] / "build"


@dataclass(frozen=True)
class Report:
    method: str
    groups: tuple[tuple[complex, int], ...]
    damping: float
    fit_error: float
    attempts: int
    proposal_stats: tuple[int, ...]
    product: object
    qr_bytes: int
    fft_length: int
    repair_width: int

    @property
    def removed(self):
        return sum(k for _, k in self.groups)


def _load(path):
    f = ct.CDLL(str(path)).certified_roots_edge_peaks
    p, i = ct.c_void_p, ct.c_int
    f.argtypes = (p, i, i, i, i, p, p, p, p, p, ct.c_double, p)
    f.restype = i
    return f


@lru_cache(maxsize=1)
def _native():
    try:
        return _load(_HOME / ("certified_roots_tiles." + LIBEXT))
    except (AttributeError, OSError):
        return None


@lru_cache(maxsize=1)
def _tables():
    """Fixed real basis tables for the first few angular and radial jets."""
    radii = np.array(_RADII)
    sizes = np.empty((len(radii), 2), dtype=np.intc)
    high = np.zeros((len(radii), _WIDTH, _JETS))
    for i, r in enumerate(radii):
        m = 1 << ceil(log2(22 / (1 - r)))
        sizes[i] = m, min(int(175 / (1 - r)), _WIDTH)
        basis = np.empty((_JETS, _WIDTH))
        if cepstrum._kernel().certified_roots_jet_basis(r, _WIDTH, _JETS - 1, basis.ctypes.data):
            raise Retry("angular jet basis unavailable")
        high[i] = basis.T
    low = high[:, :, :4].copy()
    phases = np.exp((2j * np.pi / _WIDTH) * np.arange(_WIDTH))
    data = radii, sizes, low, high, phases
    for a in data:
        a.flags.writeable = False
    return data


def _peaks(row, real, norm):
    f = _native()
    if f is None:
        raise Retry("rebuild the tile library for the angular jet screen")
    if (
        row.dtype != np.dtype(complex)
        or row.ndim != 1
        or not _WIDTH <= row.size <= 2**20 + 1
        or abs(row.strides[0]) != row.itemsize
        or not row.flags.aligned
    ):
        raise ValueError("expected a complex coefficient row or its reversal")
    table = _tables()
    out = np.empty((_MAX_SEEDS, 5))
    count = f(
        row.ctypes.data,
        row.size,
        row.strides[0] // row.itemsize,
        real,
        len(_RADII),
        *(a.ctypes.data for a in table),
        3e-14 * norm,
        out.ctypes.data,
    )
    if count == -2:
        raise MemoryError("angular jet workspace")
    if not 0 <= count <= _MAX_SEEDS:
        raise Retry("invalid peak search")
    return sorted(
        [
            (complex(x, y), int(k), ratio)
            for k, x, y, ratio, err in out[:count]
            if ratio <= 0.002 and err <= 1e-14 * norm
        ],
        key=lambda t: (t[2], -t[1]),
    )


def _local(v, real, norm):
    groups = []
    for rev, row in enumerate((v, v[::-1])):
        for z, k, _ in _peaks(row, real, norm):
            if rev:
                z = 1 / z
            if real and z.imag < 0:
                z = z.conjugate()
            if any(abs(z - u) < 0.49 * abs(1 - abs(u)) for u, _ in groups):
                continue
            groups.extend(cepstrum._reflected(z, k, real))
    return tuple(groups)


def _proposals(row, v, norm):
    amp, b = cepstrum._scores(row, 8192)
    try:
        poles = cepstrum._spectrum(b)
    except np.linalg.LinAlgError:
        poles = ()
    if poles:
        yield "moments", cepstrum._initial(row, v, amp, poles, extend=True)
    if _native() is not None:
        yield "jets", _local(v, row.dtype.kind == "f", norm)


def _cyclic(row, h, damping):
    """Fit modulo X**m-1, folding all high coefficients into the same row.

    The quotient degree can equal m. Overwrite both endpoints after lifting
    the cyclic interior. Their exact contribution is handled by the repairs.
    """
    size = len(row) - len(h) + 1
    m = 1 << (size - 2).bit_length()
    if len(h) > m or size <= 2 or not h[0] or h[-1] != 1:
        raise ValueError("invalid cyclic fit")
    wrap = np.zeros(m, dtype=row.dtype)
    wrap[: min(len(row), m)] = row[:m]
    if len(row) > m:
        wrap[: len(row) - m] += row[m:]
    fft, ifft = (np.fft.rfft, np.fft.irfft) if row.dtype.kind == "f" else (np.fft.fft, np.fft.ifft)
    rhs = fft(wrap)
    t = fft(h, m)
    regularization = (damping * np.max(abs(h))) ** 2
    interior = ifft(rhs * t.conj() / (abs(t) ** 2 + regularization), m)
    q = np.empty(size, dtype=row.dtype)
    q[1:-1] = interior[1 : size - 1]
    q[0], q[-1] = row[0] / h[0], row[-1]
    return q, m


def _repair(row, h, weight, q, damping, width):
    """Refit indices 1..width-1 while fixing all other coefficients."""
    d = len(h) - 1
    y = row[: width + d + 1].copy()
    y[width + 1 :] -= np.convolve(h, q[width + 1 : width + 1 + d])[:d]
    # The last equation is constant for the free variables. Give _fit
    # the prescribed last value directly, avoiding a multiply-divide pair.
    if h[-1] != 1:
        y /= h[-1]
        h = h / h[-1]
        h[-1] = 1
    y[-1] = q[width]
    fitted = cepstrum._fit(y, h, weight[: len(y)], damping)
    q[1:width] = fitted[1:width]


def _fit(row, h, weight, damping, width):
    if not (
        1 <= len(h) - 1 <= 64
        and h[0]
        and row.shape == weight.shape
        and 2 <= width
        and 2 * width + 2 * len(h) <= len(row)
    ):
        raise ValueError("unsupported boundary fit")
    q, m = _cyclic(row, h, damping)
    _repair(row, h, weight, q, damping, width)
    _repair(row[::-1], h[::-1], weight[::-1], q[::-1], damping, width)
    if not np.isfinite(q).all() or not q[0] or q[-1] != row[-1]:
        raise Retry("invalid cyclic solution")
    return q, m


@dataclass(frozen=True)
class Stationary:
    """Validated partial product and the disjoint disks of the quotient."""

    normwise: float
    envelope: float
    fit_n: float
    fit_e: float
    displacement: float
    refinement: enclose.Report
    verified: bool = True
    order: str = "stationary"


@lru_cache(maxsize=1)
def _residual():
    try:
        f = ct.CDLL(str(_HOME / ("certified_roots_focus." + LIBEXT))).certified_roots_edge_residual
    except (AttributeError, OSError):
        return None
    f.argtypes = (ct.c_void_p,) * 3 + (ct.c_int,) * 3 + (ct.c_void_p,)
    f.restype = ct.c_int
    return f


def _enclose_factor(roots):
    """Upper-bound each component error of the exact monic product."""
    from flint import acb, acb_poly, arb, ctx

    with cepstrum.precision_lock, ctx.workprec(512):
        f = acb_poly.from_roots([acb(complex(z)) for z in roots])
        out = np.empty((len(roots) + 1, 4))
        if len(f) != len(out):
            raise Retry("could not enclose factor")
        for i, t in enumerate(f.coeffs()):
            for j, u in ((0, t.real), (2, t.imag)):
                hi = float(u.mid())
                out[i, j] = hi
                out[i, j + 1] = float((u - hi).mid())
        if not np.isfinite(out).all():
            raise Retry("nonfinite factor coefficients")
        limit = arb(max(1.0, float(np.max(abs(out[:, ::2]))))) * arb((1, -96))
        for i, t in enumerate(f.coeffs()):
            for j, u in ((0, t.real), (2, t.imag)):
                if not abs(u - float(out[i, j]) - float(out[i, j + 1])) <= limit:
                    raise Retry("insufficient factor precision")
    return out


def _direct(v, q, roots, workers):
    """Bounds on H*q before replacing the moving factors by disk centers."""
    f = _residual()
    if f is None:
        raise Retry("rebuild --focus for boundary certificates")
    n, d = len(v) - 1, len(roots)
    if (
        not 1 <= d <= 64
        or not d < n <= 2**20
        or q.shape != (n - d + 1,)
        or v.shape != (n + 1,)
        or not 1 <= workers <= 64
    ):
        raise ValueError("invalid partial product sizes")
    v = np.require(v, dtype=complex, requirements=("C", "A"))
    q = np.require(q, dtype=complex, requirements=("C", "A"))
    h = _enclose_factor(roots)
    bounds = np.empty(2)
    status = f(v.ctypes.data, q.ctypes.data, h.ctypes.data, n, d, workers, bounds.ctypes.data)
    if status or not np.isfinite(bounds).all() or np.min(bounds) < 0:
        if status == -2:
            raise MemoryError("fit certificate workspace")
        raise Retry("partial product check unavailable")
    return float(bounds[0]), float(bounds[1])


def _stationary(v, q, z, roots, checks, stats, tol):
    """Use the full degree in the energy test, with zero cost for H."""
    n = len(v) - 1
    fit_n, fit_e = _direct(v, q, roots, checks)
    if max(fit_n, fit_e) > tol:
        raise Retry("partial product exceeds tolerance")
    y, _, _ = enclose._refine(q, z, tol, checks, stats, focus=True)
    # The disk proof allows replacing 2*(deg(q)+1) by 2*(n+1).
    delta = (1.0 + 2.0**-40) * y.normwise * ((n + 1) / len(q))
    normwise = (1.0 + 2.0**-40) * (fit_n + delta * (1 + fit_n))
    envelope = (1.0 + 2.0**-40) * (fit_e + delta * (1 + fit_e))
    if not (0 <= delta <= 1 and 0 <= normwise <= tol and 0 <= envelope <= tol):
        raise Retry("combined product bounds exceed tolerance")
    points = np.zeros((n, 4))
    points[: len(z)] = y.roots.limbs
    points[len(z) :, 0] = np.real(roots)
    points[len(z) :, 2] = np.imag(roots)
    return enclose.Refined(points), Stationary(normwise, envelope, fit_n, fit_e, delta, y.report)


def _check(v, row, q, z, roots, checks, stats, tol, info):
    large = len(q) - 1 >= 16384
    for use_disks in (large, not large):
        if use_disks:
            if len(q) - 1 < 4096 or _residual() is None or enclose._native(True) is None:
                continue
            try:
                answer = _stationary(v, q, z, roots, checks, stats, tol)
            except Retry as exc:
                if info is not None:
                    info["partial_decline"] = str(exc)
                continue
            if info is not None:
                info["verification_workers"] = answer[1].refinement.workers
            return answer
        result = np.concatenate((z, np.array(roots, dtype=complex)))
        audit = tiles._check(row, result, tol, checks, info, 1)
        if (
            audit is not None
            and audit.verified
            and 0 <= audit.normwise <= tol
            and 0 <= audit.envelope <= tol
        ):
            return result, audit
    raise Retry("unverified cluster list")


def _run(c, tol, workers, checks, info):
    if not _WIDTH <= len(c) - 1 <= 2**20 or not c[0]:
        raise Retry("expected degree 4096 through 2^20 with nonzero endpoints")
    start = perf_counter_ns()
    v = enclose._normalized(c)
    real = c.dtype.kind == "f"
    row = v.real.copy() if real else v
    norm = np.linalg.norm(row)
    weight = None
    tried = set()
    attempts = 0
    damping = 5.0e-15
    for method, groups in _proposals(row, v, norm):
        degree = sum(k for _, k in groups)
        if not 2 <= degree <= 64 or groups in tried:
            continue
        tried.add(groups)
        attempts += 1
        try:
            roots, h = cepstrum._factor(groups, real)
            if weight is None:
                weight = cepstrum._weights(row)
            # A missing DC sample of a double unit factor persists across
            # the entire quotient. Narrow full QR is economical here.
            close = min(abs(1 - abs(z)) for z, _ in groups) < 0.025
            if close and degree <= 4:
                width = len(row) - 1 - degree
                q = cepstrum._fit(row, h, weight, damping)
                m = 0
            else:
                width = 768 if close else 192
                q, m = _fit(row, h, weight, damping, width)
            err = float(np.linalg.norm(np.convolve(q, h) - row) / norm)
            if not err <= tol:
                continue
            z, stats, _, _, _ = tiles._proposal(q, workers, False, sweep=True, compact=True)
        except Retry:
            continue
        middle = perf_counter_ns()
        try:
            result, audit = _check(v, row, q, z, roots, checks, stats, tol, info)
        except Retry:
            continue
        if info is not None:
            info.update(
                used="edge",
                workers=stats[-1],
                proposal_ms=(middle - start) * 1e-6,
                certificate_ms=(perf_counter_ns() - middle) * 1e-6,
                factor_degree=degree,
                fit_attempts=attempts,
            )
        return FiveStageResult(
            result,
            audit.normwise,
            audit.envelope,
            "local" if isinstance(result, enclose.Refined) else "certified_roots",
            "edge-" + str(audit.order),
            Report(
                method,
                groups,
                damping,
                err,
                attempts,
                stats,
                audit,
                cepstrum._kernel().certified_roots_qr_bytes(width + degree - 2, degree),
                m,
                width,
            ),
        )
    raise Retry("no certified cyclic cluster fit")


def attempt(c, tol, workers=1, checks=1, info=None):
    """Forced attempt on data validated by select_roots._inputs."""
    workers, checks = index(workers), index(checks)
    if not 1 <= workers <= 64 or not 1 <= checks <= 64:
        raise ValueError("expected 1 through 64 CPU workers")
    with np.errstate(all="ignore"):
        return _run(c, tol, workers, checks, info)
