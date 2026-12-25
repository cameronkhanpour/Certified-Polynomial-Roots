"""Application models and classical stress problems for five root finders.

All solvers receive the same coefficients in binary64. Their stopping criteria differ.
  - the proposed method (serial, 1 worker, certified all-scale U <= 1e-10)
  - FastPolynomialRoots.jl 1.0.3 (AMVW structured companion QR, 1 thread)
  - PolynomialRoots.jl 1.1.0 (Skowron-Gould Laguerre + deflation, 1 thread)
  - MPSolve 3.2.1 (secular Ehrlich-Aberth, 53-bit target, 1 thread, subprocess-isolated)
  - Imbach-Moroz pwpoly (adaptive cluster mode, 53-bit target, 1 thread, subprocess-isolated)

Every distinct finite output is audited independently with Arb complex balls for
normwise (N) and tropical envelope (E) error, starting at 384 bits. The seven-radius
partial sums (U_sample) are measured through degree 4096.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from contextlib import contextmanager
import csv
from hashlib import sha256
import math
import multiprocessing as mp
import os
from pathlib import Path
from statistics import median
import struct
import subprocess
from time import perf_counter_ns
from types import SimpleNamespace

from flint import acb, arb, ctx
import numpy as np
from scipy import fft, linalg, special

from . import proposed
from .seeds import APPLICATIONS
from .proposed_audit import reconstruct
from .proposed_study import TARGET, write
from .split.adaptive_study import _digest

ROOT = Path(__file__).resolve().parents[2]
JULIA = ROOT / "benchmarks" / "julia"
MPS_LIB = ROOT / "build" / "mpsolve" / "mps_bridge.dll"
MPS_DEPS = [ROOT / "build" / "mpsolve" / "MPSolve-3.2.1-windows" / "bin"]
PW_LIB = ROOT / "build" / "pwbridge.dll"
PW_DEPS = [
    ROOT / "build" / "pwpoly" / "bin",
    ROOT / "build" / "pwdeps" / "bin",
    Path("C:/msys64/mingw64/bin"),
    Path("C:/Strawberry/c/bin"),
]


# ---------------------------------------------------------------------------
# Deterministic polynomial generators (ascending powers: a_0 + a_1 X + ... + a_n X^n)
# ---------------------------------------------------------------------------

def _qsp_poly(n: int, seed: int) -> np.ndarray:
    """QSP/QSVT complementary polynomial of exact degree n (4 | n).

    P(x) = degree-m Chebyshev approximation of 0.99 * trig(omega * x), m = n // 4,
    omega = 0.88 * m; returns z^{2m} (1 - P((z+z^-1)/2)^2) of exact degree 4m = n.
    """
    assert n % 4 == 0 and n >= 8
    m = n // 4
    omega = 0.88 * m
    if m % 2 == 1:
        ks = np.arange(1, m + 1, 2)
        vals = 2.0 * ((-1.0) ** ((ks - 1) // 2)) * special.jv(ks, omega)
        p = np.zeros(2 * m + 1, dtype=np.float64)
        for k, v in zip(ks, vals):
            p[m + k] = 0.5 * v
            p[m - k] = 0.5 * v
    else:
        ke = np.arange(0, m + 1, 2)
        vals = 2.0 * ((-1.0) ** (ke // 2)) * special.jv(ke, omega)
        vals[0] *= 0.5
        p = np.zeros(2 * m + 1, dtype=np.float64)
        p[m] = vals[0]
        for k, v in zip(ke[1:], vals[1:]):
            p[m + k] = 0.5 * v
            p[m - k] = 0.5 * v
    mfft = 1 << max(10, (4 * n).bit_length())
    peak = float(np.max(np.abs(fft.fft(p, mfft))))
    p *= 0.99 / peak
    # FFT convolution of degree 4m = n, including floating-point rounding.
    p2 = fft.irfft(fft.rfft(p, mfft) ** 2, mfft)[: n + 1]
    c = -p2
    c[2 * m] += 1.0
    # Enforce exact symmetry and verify endpoints
    c = 0.5 * (c + c[::-1])
    if c[0] == 0.0:
        c[0] = c[-1] = -p[0] * p[0]
    return np.ascontiguousarray(c, dtype=np.float64)


def _fir_spectral(n: int, seed: int) -> np.ndarray:
    """High-order FIR lowpass autocorrelation polynomial of exact degree n (even).

    Hamming-windowed sinc lowpass filter of order M = n // 2 convolved with its reversal;
    the rounded autocorrelation can split multiple zeros of the ideal square.
    """
    assert n % 2 == 0 and n >= 4
    m = n // 2
    idx = np.arange(m + 1, dtype=np.float64)
    win = 0.54 - 0.46 * np.cos(2.0 * np.pi * idx / m)
    # Cutoff 0.37*pi avoids exact sinc zero at endpoints
    fc = 0.37
    h = win * np.sinc(fc * (idx - 0.5 * m))
    h /= np.linalg.norm(h)
    mfft = 1 << max(8, (2 * n).bit_length())
    r = fft.irfft(np.abs(fft.rfft(h, mfft)) ** 2, mfft)[: m + 1]
    # Build full symmetric autocorrelation r[-m..m] in ascending powers
    c = np.concatenate([r[m:0:-1], r[: m + 1]])
    c = 0.5 * (c + c[::-1])
    assert len(c) == n + 1 and c[0] != 0.0 and c[-1] != 0.0
    return np.ascontiguousarray(c, dtype=np.float64)


def _root_music(n: int, seed: int) -> np.ndarray:
    """Root-MUSIC DoA polynomial of exact degree n = 2M - 2 for an M-sensor ULA.

    Computes diagonal sums of the sample noise-subspace projector P_N = I - Q Q^H
    in O(M K^2 + M log M) without forming the dense M x M matrix.
    """
    assert n % 2 == 0 and n >= 8
    m = n // 2 + 1
    rng = np.random.default_rng(seed)
    k_sig = min(12, max(4, m // 8))
    # Source electrical angles including one tightly spaced pair near Rayleigh limit
    base_angles = np.linspace(-2.2, 2.2, k_sig - 1)
    angles = np.concatenate([base_angles, [base_angles[0] + 0.4 * (2.0 * np.pi / m)]])
    sensors = np.arange(m, dtype=np.float64)[:, None]
    steering = np.exp(1j * sensors * angles[None, :]) / math.sqrt(m)
    # Finite-snapshot noisy array data (SNR ~ 20 dB)
    snaps = 4 * k_sig
    sig = (rng.standard_normal((k_sig, snaps)) + 1j * rng.standard_normal((k_sig, snaps))) / math.sqrt(2.0)
    noise = 0.1 * (rng.standard_normal((m, snaps)) + 1j * rng.standard_normal((m, snaps))) / math.sqrt(2.0 * m)
    data = steering @ sig + noise
    u, _, _ = linalg.svd(data, full_matrices=False)
    q = u[:, :k_sig]  # M x k_sig orthonormal signal subspace
    # Diagonal sum d in [-(M-1), M-1] of Q Q^H via FFT autocorrelation of columns
    mfft = 1 << max(8, (2 * m).bit_length())
    qf = fft.fft(q, mfft, axis=0)
    spec = np.sum(np.abs(qf) ** 2, axis=1)
    acf = fft.ifft(spec)
    # acf[d] = sum_i Q_{i+d} conj(Q_i) for d >= 0; negative lags are conj(acf[d])
    pos = acf[:m]
    neg = np.conj(pos[m - 1 : 0 : -1])
    c = -np.concatenate([neg, pos])
    c[m - 1] += float(m)
    # Ensure exact Hermitian palindromic symmetry
    c = 0.5 * (c + np.conj(c[::-1]))
    assert len(c) == n + 1 and c[0] != 0.0 and c[-1] != 0.0
    return np.ascontiguousarray(c, dtype=np.complex128)


def _prony_ar(n: int, seed: int) -> np.ndarray:
    """Schur-stable Yule-Walker AR(n) linear-prediction polynomial (ExpFit / SpectralDistances).

    Fitted to a 12-tone damped sinusoidal process plus white noise via Levinson-Durbin
    (scipy.linalg.solve_toeplitz); all n roots lie strictly inside the unit circle.
    """
    rng = np.random.default_rng(seed)
    k_modes = 12
    radii = rng.uniform(0.90, 0.992, size=k_modes)
    omegas = rng.uniform(0.08 * np.pi, 0.92 * np.pi, size=k_modes)
    amps = rng.uniform(0.5, 1.5, size=k_modes)
    lags = np.arange(n + 1, dtype=np.float64)[:, None]
    r = np.sum(amps[None, :] * (radii[None, :] ** lags) * np.cos(lags * omegas[None, :]), axis=1)
    r[0] += 1e-4 * r[0] + 1e-2  # ensures strict positive definiteness
    a = linalg.solve_toeplitz(r[:-1], -r[1:])
    # Monic polynomial z^n + a_1 z^{n-1} + ... + a_n in ascending powers: [a_n, ..., a_1, 1.0]
    c = np.empty(n + 1, dtype=np.float64)
    c[:-1] = a[::-1]
    c[-1] = 1.0
    if c[0] == 0.0:
        c[0] = 1e-12
    return np.ascontiguousarray(c, dtype=np.float64)


def _ising_fisher(n: int, seed: int) -> np.ndarray:
    """Synthetic Fisher polynomial inspired by partition functions.

    The binary entropy profile spans 240 bits before modulation. These
    coefficients do not come from a specific Ising or Potts lattice.
    """
    rng = np.random.default_rng(seed)
    t = np.linspace(0.0, 1.0, n + 1)
    # Binary entropy H2(t) in [0, 1]
    ent = np.zeros_like(t)
    mask = (t > 0.0) & (t < 1.0)
    ent[mask] = -(t[mask] * np.log2(t[mask]) + (1.0 - t[mask]) * np.log2(1.0 - t[mask]))
    exps = np.rint(240.0 * ent).astype(int) - 120
    mod = (1.0 + 0.35 * np.cos(6.0 * np.pi * t) + 0.05 * rng.standard_normal(n + 1))
    mod = np.clip(mod, 0.25, 2.0)
    c = np.ldexp(mod, exps)
    return np.ascontiguousarray(c, dtype=np.float64)


def _mandelbrot(n: int, seed: int) -> np.ndarray:
    """Compute the Mandelbrot coefficients as integers, then round to binary64."""
    k = (n + 1).bit_length() - 1
    assert (1 << k) - 1 == n and 1 <= k <= 10
    pi = [1]  # p_1(X) = 1 (deg 0), p_2 = X + 1 (deg 1), p_{k+1} has deg 2^k - 1
    for _ in range(k):
        m = len(pi)
        sq = [0] * (2 * m - 1)
        for i, a in enumerate(pi):
            if a:
                for j, b in enumerate(pi):
                    sq[i + j] += a * b
        pi = [1] + sq
    c = np.array([float(x) for x in pi], dtype=np.float64)
    assert len(c) == n + 1 and np.all(np.isfinite(c)) and c[0] != 0.0 and c[-1] != 0.0
    return np.ascontiguousarray(c, dtype=np.float64)


def _mignotte(n: int, seed: int) -> np.ndarray:
    """Classical Mignotte polynomial X^n - 2*(100*X - 1)^2 with an ultra-tight root pair."""
    c = np.zeros(n + 1, dtype=np.float64)
    c[0] = -2.0
    c[1] = 400.0
    c[2] = -20000.0
    c[n] = 1.0
    return np.ascontiguousarray(c, dtype=np.float64)


def _chebyshev_monomial(n: int, seed: int) -> np.ndarray:
    """Expand T_n in powers of X, truncate magnitudes to 53 bits, and scale by 2^(1-n)."""
    assert n <= 1024
    # Exact integer recurrence for T_k(X), then ldexp by -(n-1)
    t0 = [1]
    t1 = [0, 1]
    for _ in range(2, n + 1):
        t2 = [0] * (len(t1) + 1)
        for i, v in enumerate(t1):
            t2[i + 1] += 2 * v
        for i, v in enumerate(t0):
            t2[i] -= v
        t0, t1 = t1, t2
    # Keep the top 53 bits of the magnitude, truncating toward zero.
    shift = n - 1
    c = np.empty(n + 1, dtype=np.float64)
    for i, v in enumerate(t1):
        if v == 0:
            c[i] = 0.0
        else:
            s = -1.0 if v < 0 else 1.0
            av = abs(v)
            bl = av.bit_length()
            if bl > 53:
                top = av >> (bl - 53)
                c[i] = math.ldexp(s * float(top), (bl - 53) - shift)
            else:
                c[i] = math.ldexp(s * float(av), -shift)
    # Even degrees have a nonzero constant term.
    if c[0] == 0.0:
        raise ValueError("Use even n for monic Chebyshev with nonzero c[0]")
    assert np.all(np.isfinite(c)) and c[0] != 0.0 and c[-1] != 0.0
    return np.ascontiguousarray(c, dtype=np.float64)


def _wilkinson_scaled(n: int, seed: int) -> np.ndarray:
    """Scaled Wilkinson polynomial prod_{k=1}^n (X - k/n) rounded once from 1024-bit Arb."""
    assert n <= 512
    saved = ctx.prec
    try:
        ctx.prec = 1024
        # Balanced product tree in Arb
        factors = [[-arb(k) / arb(n), arb(1)] for k in range(1, n + 1)]
        while len(factors) > 1:
            nxt = []
            for i in range(0, len(factors), 2):
                if i + 1 == len(factors):
                    nxt.append(factors[i])
                else:
                    a, b = factors[i], factors[i + 1]
                    prod = [arb(0)] * (len(a) + len(b) - 1)
                    for ia, va in enumerate(a):
                        for ib, vb in enumerate(b):
                            prod[ia + ib] += va * vb
                    nxt.append(prod)
            factors = nxt
        poly = factors[0]
        c = np.array([float(x.mid()) for x in poly], dtype=np.float64)
    finally:
        ctx.prec = saved
    assert len(c) == n + 1 and np.all(np.isfinite(c)) and c[0] != 0.0 and c[-1] != 0.0
    return np.ascontiguousarray(c, dtype=np.float64)


def _multiscale_shells(n: int, seed: int) -> np.ndarray:
    """Five-shell tropical polynomial spanning 24 octaves (r = 2^-12, 2^-4, 1, 2^4, 2^12).

    Places 8 roots on r=2^-12, 16 on r=2^-4, n-48 on r~1, 16 on r=2^4, 8 on r=2^12.
    Dynamic range stays ~2^160 (~10^48) across all degrees, testing all-scale stability.
    """
    assert n >= 64
    rng = np.random.default_rng(seed)
    n_mid = n - 48
    # Build exact inner/outer shell factors in 512-bit Arb, then convolve with mid Gaussian polynomial
    saved = ctx.prec
    try:
        ctx.prec = 512
        shell_roots = []
        for count, log2r in ((8, -12), (16, -4), (16, 4), (8, 12)):
            r = math.ldexp(1.0, log2r)
            ph0 = rng.uniform(0.0, 2.0 * np.pi)
            for j in range(count):
                ang = ph0 + 2.0 * np.pi * j / count + rng.uniform(-0.08, 0.08)
                rad = r * (1.0 + rng.uniform(-0.05, 0.05))
                shell_roots.append(acb(rad * math.cos(ang), rad * math.sin(ang)))
        # Product of 48 shell linear factors
        shell = [acb(1)]
        for z in shell_roots:
            nxt = [acb(0)] * (len(shell) + 1)
            for i, v in enumerate(shell):
                nxt[i] -= v * z
                nxt[i + 1] += v
            shell = nxt
        shell_c = np.array([complex(float(x.real.mid()), float(x.imag.mid())) for x in shell], dtype=np.complex128)
    finally:
        ctx.prec = saved
    # Middle degree-(n-48) complex Gaussian factor (roots concentrated near |z|=1)
    mid = (rng.standard_normal(n_mid + 1) + 1j * rng.standard_normal(n_mid + 1)) / math.sqrt(2.0)
    c = np.convolve(mid, shell_c)
    assert len(c) == n + 1 and np.all(np.isfinite(c)) and c[0] != 0.0 and c[-1] != 0.0
    return np.ascontiguousarray(c, dtype=np.complex128)


GENERATORS = {
    "qsp_complementary": (_qsp_poly, (64, 256, 1024, 4096, 16384)),
    "fir_spectral": (_fir_spectral, (64, 256, 1024, 4096, 16384)),
    "root_music": (_root_music, (64, 256, 1024, 4096, 16384)),
    "prony_ar": (_prony_ar, (64, 256, 1024, 4096)),
    "ising_fisher": (_ising_fisher, (64, 256, 1024, 4096, 16384)),
    "multiscale_shells": (_multiscale_shells, (64, 256, 1024, 4096, 16384)),
    "mignotte": (_mignotte, (64, 256, 1024, 4096, 16384)),
    "mandelbrot": (_mandelbrot, (63, 255, 511, 1023)),
    "chebyshev_monomial": (_chebyshev_monomial, (64, 128, 256, 512, 768)),
    "wilkinson_scaled": (_wilkinson_scaled, (64, 128, 256, 512)),
}

LARGE_FAMILIES = ("qsp_complementary", "fir_spectral", "root_music", "ising_fisher", "multiscale_shells", "mignotte")


# ---------------------------------------------------------------------------
# Subprocess-isolated workers with strict timeouts for MPSolve and pwpoly
# ---------------------------------------------------------------------------

APPROXIMATION_BITS = 53


def _mpsolve_proc(pipe):
    import ctypes as ct
    handles = [os.add_dll_directory(str(d.resolve())) for d in MPS_DEPS if d.exists()]
    lib = ct.CDLL(str(MPS_LIB.resolve()))
    fn = lib.compare_mpsolve
    fn.argtypes = [ct.c_int, ct.c_void_p, ct.c_void_p, ct.c_int, ct.c_int]
    fn.restype = ct.c_int
    pipe.send("ready")
    while True:
        req = pipe.recv()
        if req is None:
            break
        a = req
        c = np.ascontiguousarray(a, dtype=np.complex128)
        n = len(c) - 1
        out = np.full(n, np.nan, dtype=np.complex128)
        t0 = perf_counter_ns()
        rc = fn(n, c.ctypes.data, out.ctypes.data, APPROXIMATION_BITS, 1)
        dt = perf_counter_ns() - t0
        pipe.send((dt, rc, out))
    for h in handles:
        h.close()


def _pwpoly_proc(pipe):
    from pwpoly_compare import PiecewiseSolver
    os.environ["PWPOLY_DLL_DIRS"] = os.pathsep.join(str(d.resolve()) for d in PW_DEPS if d.exists())
    solver = PiecewiseSolver(PW_LIB)
    pipe.send("ready")
    while True:
        req = pipe.recv()
        if req is None:
            break
        a = req
        t0 = perf_counter_ns()
        try:
            z, rec = solver.attempt(a, budget=0, seed=None, accuracy=APPROXIMATION_BITS)
            dt = perf_counter_ns() - t0
            rc = rec["status"]
        except Exception:
            dt = perf_counter_ns() - t0
            rc, z = -99, np.empty(0, dtype=np.complex128)
        pipe.send((dt, rc, z))


class IsolatedRunner:
    def __init__(self, target):
        self.target = target
        self.proc = None
        self.pipe = None

    def _start(self):
        self.close()
        parent, child = mp.Pipe()
        self.proc = mp.Process(target=self.target, args=(child,), daemon=True)
        self.proc.start()
        child.close()
        if not parent.poll(20.0) or parent.recv() != "ready":
            self.close()
            raise RuntimeError(f"worker {self.target.__name__} failed to start")
        self.pipe = parent

    def run(self, c: np.ndarray, timeout: float):
        if self.proc is None or not self.proc.is_alive():
            self._start()
        self.pipe.send(c)
        if self.pipe.poll(timeout):
            try:
                return self.pipe.recv()
            except EOFError:
                self.close()
                return int(timeout * 1e9), -98, np.empty(0, dtype=np.complex128)
        # Timed out: terminate and restart cleanly on next call
        self.close()
        return int(timeout * 1e9), -999, np.empty(0, dtype=np.complex128)

    def close(self):
        if self.pipe is not None:
            try:
                if self.proc is not None and self.proc.is_alive():
                    self.pipe.send(None)
            except Exception:
                pass
            self.pipe.close()
            self.pipe = None
        if self.proc is not None:
            self.proc.join(timeout=1.0)
            if self.proc.is_alive():
                self.proc.terminate()
                self.proc.join(timeout=2.0)
            self.proc = None


@contextmanager
def julia_worker():
    cmd = [
        "julia",
        "--startup-file=no",
        "--threads=1",
        "--project=" + str(JULIA),
        str(JULIA / "simax_worker.jl"),
    ]
    with subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as p:
        try:
            info = p.stdout.readline().decode().strip()
            if len(info.split()) != 3:
                raise RuntimeError(f"Julia handshake failed: {info!r}")
            print("Julia/FPR/PR:", info, flush=True)
            yield p
        finally:
            p.stdin.close()
            p.wait()


def call_solver(c: np.ndarray, solver: str, jproc, mps: IsolatedRunner, pw: IsolatedRunner, timeout: float):
    buf = c.copy()
    n = len(buf) - 1
    if solver == "proposed":
        t0 = perf_counter_ns()
        r = proposed.solve(buf, TARGET, workers=1)
        dt = perf_counter_ns() - t0
        return dt, 0, r, _digest(r)[1]
    if solver == "proposed6":
        t0 = perf_counter_ns()
        r = proposed.solve(buf, TARGET, workers=6)
        dt = perf_counter_ns() - t0
        return dt, 0, r, _digest(r)[1]
    if solver in ("FPR", "PolynomialRoots"):
        jproc.stdin.write(struct.pack("=iii", 1 if solver == "FPR" else 2, n, int(np.iscomplexobj(buf))))
        jproc.stdin.write(buf)
        jproc.stdin.flush()
        while True:
            line = jproc.stdout.readline()
            if not line:
                raise RuntimeError("Julia worker terminated")
            if line.strip() == b"ROOTS-RESULT":
                break
        dt, size = struct.unpack("=Qi", jproc.stdout.read(12))
        z = np.frombuffer(jproc.stdout.read(size * 16), dtype=np.complex128).copy()
        rc = 0 if size == n else -1
    elif solver == "MPSolve":
        dt, rc, z = mps.run(buf, timeout)
    elif solver == "pwpoly":
        dt, rc, z = pw.run(buf, timeout)
    else:
        raise ValueError(solver)
    ans = SimpleNamespace(
        dyadic_roots=lambda z=z: [acb(complex(w)) for w in z],
        roots=z,
        detail=solver if rc == 0 else f"{solver}:rc={rc}",
        normwise=math.inf,
        envelope=math.inf,
        uniform=math.inf,
    )
    return dt, rc, ans, sha256(z).hexdigest()


def run_benchmark(out_csv: Path, max_n: int, timeout: float, include_large: bool):
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    os.environ["MKL_NUM_THREADS"] = "1"
    os.environ["OMP_NUM_THREADS"] = "1"

    mps = IsolatedRunner(_mpsolve_proc)
    pw = IsolatedRunner(_pwpoly_proc)

    # Build ordered case list
    case_list = []
    for fam, (gen, degs) in GENERATORS.items():
        for deg in degs:
            if deg <= max_n:
                seed = APPLICATIONS[fam, deg]
                case_list.append((fam, deg, seed, gen(deg, seed)))
    if include_large:
        for fam in LARGE_FAMILIES:
            gen, _ = GENERATORS[fam]
            deg = 65536
            seed = APPLICATIONS[fam, deg]
            case_list.append((fam, deg, seed, gen(deg, seed)))

    out_csv.parent.mkdir(parents=True, exist_ok=True)
    try:
        with julia_worker() as jproc, out_csv.open("w", newline="") as f:
            writer = None
            for cid, (fam, deg, seed, c) in enumerate(case_list):
                h = sha256(c).hexdigest()
                if deg <= 4096:
                    methods = ["proposed", "FPR", "PolynomialRoots", "MPSolve", "pwpoly"]
                    repeats = 3 if deg <= 1024 else 2
                elif deg == 16384:
                    methods = ["proposed", "FPR", "MPSolve", "pwpoly"]
                    repeats = 1
                else:  # 65536
                    methods = ["proposed", "proposed6", "pwpoly"]
                    repeats = 1

                # Warmup (untimed) for small/medium cases; skip redundant warmup above 4096
                timed_out = set()
                if deg <= 4096:
                    for m in methods:
                        dt, rc, _, _ = call_solver(c, m, jproc, mps, pw, timeout)
                        if rc == -999:
                            timed_out.add(m)

                checks = {}
                timed_rows = []
                for rep in range(repeats):
                    offset = (cid + rep) % len(methods)
                    order = methods[offset:] + methods[:offset]
                    for slot, m in enumerate(order):
                        if m in timed_out:
                            dt, rc, ans, key = int(timeout * 1e9), -999, SimpleNamespace(
                                roots=np.empty(0, dtype=np.complex128), detail=f"{m}:timeout", uniform=math.inf
                            ), ""
                        else:
                            dt, rc, ans, key = call_solver(c, m, jproc, mps, pw, timeout)
                            if rc == -999:
                                timed_out.add(m)
                        timed_rows.append((m, rep, slot, dt * 1e-6, rc, ans, key))

                # Independent 384-bit Arb product audit outside timed loop
                for m, rep, slot, ms, rc, ans, key in timed_rows:
                    if (m, key) not in checks:
                        if rc != 0 or len(ans.roots) != deg or (
                            m not in ("proposed", "proposed6") and not np.all(np.isfinite(ans.roots))
                        ):
                            checks[m, key] = (math.inf, math.inf, 0, math.inf)
                        else:
                            checks[m, key] = reconstruct(c, ans, deg <= 4096)
                    n_err, e_err, bits_used, u_samp = checks[m, key]
                    writer = write(
                        f,
                        writer,
                        dict(
                            case=cid,
                            family=fam,
                            degree=deg,
                            seed=seed,
                            solver=m,
                            rep=rep,
                            slot=slot,
                            ms=round(ms, 4),
                            status=rc,
                            detail=ans.detail,
                            input_sha256=h,
                            output_sha256=key,
                            N=n_err,
                            E=e_err,
                            sampled=u_samp if bits_used and u_samp is not None else "",
                            bits=bits_used,
                            certified_U=ans.uniform if m in ("proposed", "proposed6") else "",
                            pass_N=int(n_err <= TARGET),
                            pass_NE=int(max(n_err, e_err) <= TARGET),
                            pass_U=int(u_samp <= TARGET) if bits_used and u_samp is not None else "",
                        ),
                    )
                # Progress readout per case
                by_m = defaultdict(list)
                for m, _, _, ms, rc, _, key in timed_rows:
                    by_m[m].append((ms, rc, checks[m, key]))
                parts = []
                for m in methods:
                    med = median(x[0] for x in by_m[m])
                    rc0 = by_m[m][0][1]
                    ne, ee, _, _ = by_m[m][0][2]
                    tag = "TO" if rc0 == -999 else ("ERR" if rc0 != 0 else ("OK" if max(ne, ee) <= TARGET else ("N-only" if ne <= TARGET else "FAIL")))
                    parts.append(f"{m}={med:.1f}ms[{tag}]")
                print(f"[{cid+1:2d}/{len(case_list)}] {fam:18s} n={deg:5d} | " + "  ".join(parts), flush=True)
    finally:
        mps.close()
        pw.close()


def validate_generators():
    for fam, (gen, degs) in GENERATORS.items():
        all_degs = list(degs) + ([65536] if fam in LARGE_FAMILIES else [])
        for deg in all_degs:
            seed = APPLICATIONS[fam, deg]
            c = gen(deg, seed)
            assert len(c) == deg + 1 and np.all(np.isfinite(c)) and c[0] != 0 and c[-1] != 0
            nz = np.abs(c[c != 0])
            span_log2 = math.log2(float(nz.max())) - math.log2(float(nz.min()))
            print(f"  OK {fam:18s} n={deg:5d} dtype={str(c.dtype):10s} span={span_log2:6.1f} bits  |c0|={abs(c[0]):.2e} |cn|={abs(c[-1]):.2e}")


def resume_large(out_csv: Path, timeout: float):
    """Run any missing n=65536 LARGE_FAMILIES cases and append to out_csv."""
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    os.environ["MKL_NUM_THREADS"] = "1"
    os.environ["OMP_NUM_THREADS"] = "1"
    with out_csv.open("r", newline="") as f:
        rows = list(csv.DictReader(f))
    fieldnames = list(rows[0].keys())
    # Keep existing rows for cases <= 48 (avoid duplicating fir_spectral timeout)
    done_large = {r["family"] for r in rows if int(r["degree"]) == 65536}
    pw = IsolatedRunner(_pwpoly_proc)
    try:
        with out_csv.open("a", newline="") as f:
            w = csv.DictWriter(f, fieldnames=fieldnames, lineterminator="\n")
            base_cid = 47
            for offset, fam in enumerate(LARGE_FAMILIES):
                cid = base_cid + offset
                if fam in done_large:
                    continue
                deg = 65536
                seed = APPLICATIONS[fam, deg]
                c = GENERATORS[fam][0](deg, seed)
                h = sha256(c).hexdigest()
                parts = []
                for slot, m in enumerate(["proposed", "proposed6", "pwpoly"]):
                    if m in ("proposed", "proposed6"):
                        t0 = perf_counter_ns()
                        ans = proposed.solve(c.copy(), TARGET, workers=1 if m == "proposed" else 6)
                        ms = (perf_counter_ns() - t0) * 1e-6
                        rc = 0
                        key = _digest(ans)[1]
                        ne, ee, b, us = reconstruct(c, ans, False)
                        cert_u = ans.uniform
                    else:
                        dt, rc, z = pw.run(c.copy(), timeout)
                        ms = dt * 1e-6
                        key = sha256(z).hexdigest()
                        ans = SimpleNamespace(
                            dyadic_roots=lambda z=z: [acb(complex(x)) for x in z],
                            roots=z,
                            detail=f"pwpoly:rc={rc}",
                        )
                        if rc == 0 and len(z) == deg and np.all(np.isfinite(z)):
                            ne, ee, b, us = reconstruct(c, ans, False)
                        else:
                            ne, ee, b, us = math.inf, math.inf, 0, ""
                        cert_u = ""
                    w.writerow(
                        dict(
                            case=cid, family=fam, degree=deg, seed=seed, solver=m, rep=0, slot=slot,
                            ms=round(ms, 4), status=rc, detail=ans.detail, input_sha256=h, output_sha256=key,
                            N=ne, E=ee, sampled=us if us is not None else "", bits=b, certified_U=cert_u,
                            pass_N=int(ne <= TARGET), pass_NE=int(max(ne, ee) <= TARGET),
                            pass_U="",
                        )
                    )
                    tag = "TO" if rc == -999 else ("OK" if max(ne, ee) <= TARGET else "FAIL")
                    parts.append(f"{m}={ms:.1f}ms[{tag},N={ne:.1e},E={ee:.1e}]")
                f.flush()
                print(f"[{cid+1:2d}/53] {fam:18s} n={deg:5d} | " + "  ".join(parts), flush=True)
    finally:
        pw.close()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--validate", action="store_true")
    p.add_argument("--out", type=Path, default=ROOT / "benchmarks" / "results" / "certified_roots" / "applications_study.csv")
    p.add_argument("--max-n", type=int, default=16384)
    p.add_argument("--timeout", type=float, default=40.0,
                   help="seconds per MPSolve or pwpoly call (default 40)")
    p.add_argument("--large", action="store_true", help="Also run n=65536 panel for the proposed method and pwpoly")
    p.add_argument("--resume-large", action="store_true", help="Append missing n=65536 cases to --out")
    args = p.parse_args()
    if args.validate:
        validate_generators()
    elif args.resume_large:
        resume_large(args.out, args.timeout)
    else:
        run_benchmark(args.out, args.max_n, args.timeout, args.large)


if __name__ == "__main__":
    main()
