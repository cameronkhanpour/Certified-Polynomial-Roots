"""Single-thread comparisons, complete coefficient checks, and path statistics.

Run from the repo root with numpy and python-flint >= 0.8.
"""
import argparse
import csv
import ctypes as ct
import itertools
import math
from pathlib import Path
import os
import platform
import statistics
import struct
import subprocess
import sys
import tempfile
import time

import numpy as np

from verify_roots import backward_errors

LIBEXT = {"Windows": "dll", "Darwin": "dylib"}.get(platform.system(), "so")
INT, DBL, PTR = ct.c_int, ct.c_double, ct.c_void_p


class TropicalStats(ct.Structure):
    _fields_ = [("splits", INT), ("rejections", INT), ("block", INT), ("kappa", DBL)]


class Stats(ct.Structure):
    _fields_ = [("tropical", TropicalStats), ("attempted", INT), ("accepted", INT),
                ("qr", INT), ("bound", DBL)]


class Report(ct.Structure):
    _fields_ = [("stats", Stats), ("max_qr", INT), ("lifted", INT),
                ("retries", INT), ("recovered", INT), ("deflated", INT),
                ("power_drop", INT)]


class Library:
    def __init__(self, path, bounded=False):
        self.lib = ct.CDLL(str(Path(path).resolve()))
        self.extended = hasattr(self.lib, "polyroots_solve_real_ex")
        self.functions = {}
        for tag in ("real", "complex"):
            suffix = "_bounded" if bounded else "_ex" if self.extended else ""
            fn = getattr(self.lib, "polyroots_solve_" + tag + suffix)
            fn.argtypes = [INT, PTR, PTR, ct.POINTER(Report)]
            fn.restype = INT
            self.functions[tag] = fn

    def solve(self, a):
        tag = "complex" if np.iscomplexobj(a) else "real"
        x = np.ascontiguousarray(a, dtype=np.complex128 if tag == "complex" else np.float64)
        out = np.full(len(x) - 1, np.nan, dtype=np.complex128)
        info = Report()
        f = self.functions[tag]
        args = (len(out), x.ctypes.data, out.ctypes.data, ct.byref(info))
        t = time.perf_counter_ns()
        status = f(*args)
        return status, out, info, (time.perf_counter_ns() - t) / 1e6


def polynomial(name, d, seed):
    """Ascending binary64 coefficients. d is a base size, not always the final degree."""
    rng = np.random.default_rng(seed)
    a = rng.normal(size=d + 1)
    power = np.polynomial.polynomial.polypow

    def ring(n):
        x = np.zeros(n + 1)
        x[0], x[-1] = -1, 1
        return x

    if name == "real":
        return a
    if name == "complex":
        return a + 1j * rng.normal(size=d + 1)
    if name == "ones":
        return np.ones(d + 1)
    if name == "unity":
        return ring(d)
    if name == "double-ring":
        return power(ring(d // 2), 2)
    if name == "near-ring":
        b = ring(d // 2)
        c = b.copy()
        c[0] += 1e-6
        return np.convolve(b, c)
    if name.startswith(("dense", "integer", "hybrid")) and name != "integer-square":
        family, mult = name.split("-")
        x = {"dense": a, "integer": np.sign(a), "hybrid": ring(d)}[family]
        return np.convolve(x, power([-1.0, 1.0], int(mult)))
    if name == "off":
        return np.convolve(a, power([-0.875, 1.0], 8))
    if name == "pair":
        return np.convolve(a, power([1.0, -0.6, 1.0], 5))
    if name == "complex-cluster":
        return np.convolve(a + 1j * rng.normal(size=d + 1), power([-(0.8+0.6j), 1.0], 7))
    if name in ("gaussian-7", "gaussian-square"):
        # Exact Gaussian integer products for multiplicity tests.
        x = np.sign(a)+1j*np.sign(rng.normal(size=d+1))
        if name == "gaussian-7":
            return np.convolve(x, power([-1.-2j, 2.], 7))
        return power(x[:d//2+1], 2)
    if name in ("square", "integer-square", "cube", "complex-square"):
        m = 3 if name == "cube" else 2
        x = a[:d // m + 1]
        if name == "integer-square":
            x = np.sign(x)
        if name == "complex-square":
            x = x + 1j * rng.normal(size=len(x))
        return power(x, m)
    if name.startswith(("orders-", "offsets-", "phases-", "damaged-")):
        # Products with unrelated angular grids and long empty stretches
        # near both ends. Use the same orders across all four variants.
        family, count = name.split("-")
        m = int(count)
        k = d//m
        if k < 2:
            raise ValueError("base too small for the requested number of factors")
        orders = rng.integers(k//2, 3*k//2+1, m)
        if family == "phases":
            shifts = np.exp(2j*np.pi*rng.random(m))
        elif family == "offsets":
            shifts = 1.0+1.e-7*(rng.normal(size=m)+1j*rng.normal(size=m))
        else:
            shifts = np.ones(m)
        f = np.ones(1, dtype=shifts.dtype)
        for h, t in zip(orders, shifts):
            b = np.zeros(len(f)+h, dtype=f.dtype)
            b[:len(f)] = -t*f
            b[h:] += f
            f = b
        if family == "damaged":
            f[int(np.sum(orders[:m//2]))] += 2.**-32
        return f
    if name == "parabolic":
        return a * np.exp(-600.0 * np.linspace(-1, 1, d + 1)**2)
    if name == "full-range":
        return np.exp(706 - 1440 * np.linspace(-1, 1, d + 1)**2)
    if name == "near-square":
        x = a[:d//2+1]
        return np.convolve(x, x + 1e-8 * rng.normal(size=len(x)))
    if name == "dynamic":
        return a * 10.0**rng.uniform(-300, 300, d + 1)
    if name == "flat-spectrum":
        return np.exp(-700.0 * np.linspace(-1, 1, d + 1)**2)
    if name == "littlewood":
        return np.sign(a)
    if name in ("fourth", "seventh", "split-square"):
        if name == "split-square":
            x = a[:d//2+1]
            return np.convolve(x, x + 1e-4 * rng.normal(size=len(x)))
        m = 4 if name == "fourth" else 7
        return power(a[:d//m+1], m)
    if name == "thick":
        m = d//3
        return np.convolve(a[:d-m+1], power([-1., 1.], m))
    if name == "trinomial":
        return power(np.r_[1., 1., np.zeros(17), 1.], d//19)
    if name == "mignotte":
        x = np.zeros(d+1)
        x[:3], x[-1] = [-2., 8., -8.], 1.
        return x
    if name == "chirp":
        return np.exp((1j*np.pi/(d+1))*np.arange(d+1)**2)
    if name in ("binomial", "elliptic", "wilkinson", "chebyshev"):
        # Use a single power-of-two rescaling, allowing >1024 bits of
        # total spread while keeping both endpoints. Inputs are rounded.
        if name == "wilkinson":
            # Exact product with roots 1/2+j/d, then one binary64 rounding.
            from flint import fmpz_poly
            factors = [fmpz_poly([-d-2*j, 2*d]) for j in range(1, d+1)]
            while len(factors) > 1:
                odd = [factors[-1]] if len(factors) % 2 else []
                factors = [u*v for u, v in zip(factors[::2], factors[1::2])] + odd
            terms = list(map(int, factors[0]))
        elif name == "chebyshev":
            terms = [0]*(d+1)
            for k in range(d//2+1):
                v = d*math.comb(d-k, k) // (d-k)
                terms[d-2*k] = (-1)**k * ((v << (d-2*k)) // 2)
        else:
            terms = [math.comb(d, k) for k in range(d+1)]
        scale = 1 << max(0, max(abs(x).bit_length() for x in terms)-1000)
        b = np.array([x/scale for x in terms])
        if name == "elliptic":
            b = np.sqrt(b)*a
        if not np.all(np.isfinite(b)) or not b[-1] or (not b[0] and name != "chebyshev"):
            raise ValueError("reduce size to fit binary64 and generator exponent range")
        return b
    if name == "wild":
        return np.sign(a) * 10.0**rng.uniform(-16, 16, d + 1)
    if name == "random-cluster":
        # Vary degree, center, phase and number of clusters, including real conjugate pairs.
        x = a if seed % 2 else a + 1j * rng.normal(size=d + 1)
        for _ in range(rng.integers(1, 4)):
            z = np.exp(rng.uniform(-0.4, 0.4) + 2j * np.pi * rng.random())
            h = [abs(z)**2, -2*z.real, 1.0] if seed % 2 else [-z, 1.0]
            x = np.convolve(x, power(h, int(rng.integers(2, 12))))
        return x
    raise ValueError(name)


DEFAULT = "real,complex,hybrid-5,dense-5,integer-10,complex-cluster,square,integer-square,pair"


def check(a, roots, status, *, tight=False):
    if status:
        return {"check": "solver-failed"}
    try:
        nb, eb, radius, bits = backward_errors(a, roots, tight=tight)
    except (ValueError, ArithmeticError) as exc:
        return {"check": str(exc)}
    return {"check": "ok" if max(nb, eb) <= 1e-10 else "large-error",
            "normwise": nb, "envelope": eb, "width": radius, "bits": bits}


def julia_runs(problems, repeats, *, crossover=False, tolerance=1.e-10, accelerated=False):
    """Run in a batch to keep Julia startup, compilation, and I/O off the clock."""
    if accelerated and not crossover:
        raise ValueError("Accelerated mode requires the crossover worker")
    project = Path(__file__).resolve().parent / "julia"
    with tempfile.TemporaryDirectory() as folder:
        src = Path(folder) / "input.bin"
        dst = Path(folder) / "output.bin"
        with src.open("wb") as f:
            for d, seed, name in problems:
                a = polynomial(name, d, seed)
                f.write(struct.pack("=ii", len(a)-1, int(np.iscomplexobj(a))))
                a.astype(np.complex128 if np.iscomplexobj(a) else np.float64).tofile(f)
        env = dict(os.environ, OPENBLAS_NUM_THREADS="1", JULIA_NUM_THREADS="1", OMP_NUM_THREADS="1")
        worker = "crossover_worker.jl" if crossover else "recovery_worker.jl"
        cmd = ["julia", "--startup-file=no", f"--project={project}",
               project / worker, src, dst, str(repeats)]
        if crossover:
            cmd.append(str(tolerance))
            if accelerated:
                cmd.append("accelerated")
        subprocess.run(cmd, check=True, env=env, stdout=subprocess.DEVNULL)
        with dst.open("rb") as f:
            for _ in range(len(problems)*(4 if accelerated else 3 if crossover else 1)):
                runs = []
                for _ in range(repeats):
                    ns, count = struct.unpack("=Qi", f.read(12))
                    roots = np.fromfile(f, np.complex128, count=count)
                    if len(roots) != count:
                        raise ValueError("incomplete Julia result")
                    runs.append((int(count == 0), roots, None, ns/1e6))
                yield runs
            if f.read(1):
                raise ValueError("extra Julia results")


def summarize(a, tag, results, extended):
    status, roots, report, _ = results[0]
    times = [r[-1] for r in results]
    data = dict(solver=tag, n=len(a)-1, status=status, median_ms=statistics.median(times),
                min_ms=min(times), max_ms=max(times), repeats=len(times))
    if report is not None:
        info = report.stats
        data.update(splits=info.tropical.splits, stage2=info.attempted,
                    accepted=info.accepted, qr=info.qr)
        if extended:
            for key in ("max_qr", "lifted", "retries", "recovered", "deflated", "power_drop"):
                data[key] = getattr(report, key)
    # Random QR shifts can give different root sets. Verify each distinct
    # output and report the worst measured errors across repetitions.
    unique = {}
    for rc, z, _, _ in results:
        key = (rc, z.tobytes())
        if key not in unique:
            unique[key] = check(a, z, rc)
        if rc:
            data["status"] = rc
    data["distinct"] = len(unique)
    data["check"] = "ok"
    for result in unique.values():
        if result["check"] != "ok":
            data["check"] = result["check"]
        for key in ("normwise", "envelope", "width", "bits"):
            if key in result:
                data[key] = max(result[key], data.get(key, 0))
    return data


def peak_mib():
    """High-water mark of the process through solving, before verification."""
    if os.name == "nt":
        import psutil
        return psutil.Process().memory_info().peak_wset / 2**20
    import resource
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return rss / (2**20 if sys.platform == "darwin" else 1024)


def isolated(args, tasks):
    # The OS peak cannot be reset portably, so start a fresh process per case.
    errors = 0
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as directory, args.output.open("w", encoding="utf8", newline="") as fd:
        out = Path(directory) / "case.csv"
        writer = None
        for d, seed, case in tasks:
            cmd = [sys.executable, __file__, "--memory", "--sizes", str(d),
                   "--cases", case, "--seeds", str(seed), "--repeat", str(args.repeat),
                   "--output", str(out)]
            if args.bounded:
                cmd.append("--bounded")
            for spec in args.solver:
                cmd.extend(["--solver", spec])
            result = subprocess.run(cmd, stdout=subprocess.DEVNULL)
            if result.returncode not in (0, 1):
                result.check_returncode()
            with out.open(encoding="utf8") as src:
                row, = list(csv.DictReader(src))
            if writer is None:
                writer = csv.DictWriter(fd, fieldnames=row, lineterminator="\n")
                writer.writeheader()
            writer.writerow(row)
            fd.flush()
            errors += row["check"] != "ok"
            print(row["n"], case, row["check"], row["median_ms"], row["peak_mib"], flush=True)
            out.unlink()
    return int(bool(errors))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", action="append", metavar="NAME=PATH")
    parser.add_argument("--julia", action="store_true",
                        help="include FastPolynomialRoots, alone if no --solver")
    parser.add_argument("--bounded", action="store_true",
                        help="call the bounded entry points of every C library")
    parser.add_argument("--memory", action="store_true",
                        help="new process per case, measure peak MiB (psutil needed on Windows)")
    parser.add_argument("--sizes", default="512,1024,2048,4096")
    parser.add_argument("--cases", default=DEFAULT)
    parser.add_argument("--seeds", default="87341", help="comma list or start:stop")
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--output", type=Path, default=Path("build/recovery.csv"))
    args = parser.parse_args()
    if args.repeat < 1:
        parser.error("--repeat must be positive")
    if not args.julia and not args.solver:
        args.solver = [f"polyroots=build/libpolyroots.{LIBEXT}"]
    libs = {tag: Library(path, args.bounded) for tag, path in
            (s.split("=", 1) for s in (args.solver or []))}
    sizes = map(int, args.sizes.split(","))
    if ":" in args.seeds:
        seeds = range(*map(int, args.seeds.split(":")))
    else:
        seeds = map(int, args.seeds.split(","))
    tasks = list(itertools.product(sizes, seeds, args.cases.split(",")))
    if not tasks:
        parser.error("no problems selected")
    if args.memory:
        if args.julia or len(libs) != 1:
            parser.error("--memory requires a single C library")
        if len(tasks) > 1:
            return isolated(args, tasks)
    julia = julia_runs(tasks, args.repeat) if args.julia else None
    fields = ("solver case base n seed status median_ms min_ms max_ms repeats distinct splits "
              "stage2 accepted qr max_qr lifted retries recovered deflated power_drop check normwise envelope width bits")
    if args.memory:
        fields += " peak_mib"
    problems = 0
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("w", newline="", encoding="utf-8") as fd:
        writer = csv.DictWriter(fd, fieldnames=fields.split(), lineterminator="\n")
        writer.writeheader()
        for lib in libs.values():
            for case in ("real", "complex", "dense-5"):
                lib.solve(polynomial(case, 512, 0))
        for d, seed, case in tasks:
            a = polynomial(case, d, seed)
            runs = {k: [] for k in libs}
            if julia is not None:
                runs["Julia-FPR"] = next(julia)
            for rep in range(args.repeat):
                for tag in (libs if rep % 2 == 0 else reversed(libs)):
                    runs[tag].append(libs[tag].solve(a))
            for tag, results in runs.items():
                peak = peak_mib() if args.memory else None
                data = summarize(a, tag, results, tag in libs and libs[tag].extended)
                if peak is not None:
                    data.update(peak_mib=round(peak, 2))
                data.update(case=case, base=d, seed=seed)
                problems += data["check"] != "ok"
                writer.writerow(data)
            fd.flush()
    if julia is not None:
        julia.close()
    print(f"Wrote {args.output} with {problems} failed or inconclusive checks.")
    return int(bool(problems))


if __name__ == "__main__":
    sys.exit(main())
