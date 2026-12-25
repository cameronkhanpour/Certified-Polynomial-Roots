"""SIMAX study. Alternate complete package calls on the same binary inputs."""
from __future__ import annotations

import argparse
from collections import defaultdict
from contextlib import contextmanager
from hashlib import sha256
import math
from pathlib import Path
from statistics import median
import struct
import subprocess
from time import perf_counter_ns
from types import SimpleNamespace
import numpy as np
from flint import acb

from recovery import polynomial
from . import proposed
from .proposed_audit import reconstruct
from .proposed_study import TARGET, write, reader
from .split.adaptive_study import _digest

JULIA = Path(__file__).resolve().parents[1] / "julia"


def cases():
    for n in (32, 96, 256, 1024, 4096):
        for j, family in enumerate(
            ("real", "complex", "littlewood", "double-ring", "integer-10", "graded")
        ):
            seed = 411067 + n * 31 + j
            if family == "graded":
                c = np.ldexp(
                    polynomial("real", n, seed), np.rint(np.linspace(-20, 20, n + 1)).astype(int)
                )
            else:
                c = polynomial(family, n - 10 if family == "integer-10" else n, seed)
            assert len(c) == n + 1 and c[0] and c[-1]
            yield family, seed, np.ascontiguousarray(c)


@contextmanager
def worker():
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
                raise RuntimeError(f"Julia version handshake failed: {info!r}")
            print("Julia, FPR, PolynomialRoots", info, "NumPy", np.__version__, flush=True)
            yield p
        finally:
            p.stdin.close()
            p.wait()


def call(c, solver, p):
    buf = c.copy()
    if solver == "proposed":
        start = perf_counter_ns()
        r = proposed.solve(buf, TARGET, workers=1)
        dt = perf_counter_ns() - start
        return dt, r, _digest(r)[1]
    if solver == "numpy":
        descending = buf[::-1].copy()
        start = perf_counter_ns()
        roots = np.roots(descending)
        dt = perf_counter_ns() - start
        z = np.ascontiguousarray(roots, dtype=np.complex128)
    else:
        p.stdin.write(
            struct.pack("=iii", 1 if solver == "FPR" else 2, len(c) - 1, int(np.iscomplexobj(c)))
        )
        p.stdin.write(buf)
        p.stdin.flush()
        while True:
            line = p.stdout.readline()
            if not line:
                raise RuntimeError("Julia stream terminated before result")
            if line.strip() == b"ROOTS-RESULT":
                break
            if line.strip():
                print("Julia diagnostic", line[:120], flush=True)
        dt, size = struct.unpack("=Qi", p.stdout.read(12))
        if not 0 <= size <= len(c):
            raise RuntimeError(f"unexpected Julia response length {size}")
        z = np.frombuffer(p.stdout.read(size * 16), dtype=np.complex128)
    # Reuse the exact same reconstruction code for the complex128 lists.
    return (
        dt,
        SimpleNamespace(
            dyadic_roots=lambda: [acb(complex(w)) for w in z],
            roots=z,
            detail=solver,
            normwise=math.inf,
            envelope=math.inf,
            uniform=math.inf,
        ),
        sha256(z).hexdigest(),
    )


def run(out, limit):
    with worker() as p, out.open("w", newline="") as file:
        writer = None
        for i, (family, seed, c) in enumerate(cases()):
            if len(c) - 1 > limit:
                break
            h = sha256(c).hexdigest()
            methods = ["proposed", "FPR", "PolynomialRoots"]
            if len(c) <= 257:
                methods.append("numpy")
            results, checks = [], {}
            # One untimed warm-up per method and case, followed by two
            # complete rotations of the order.
            for rep in range(-1, 2 * len(methods)):
                offset = (i + rep) % len(methods)
                for slot, method in enumerate(methods[offset:] + methods[:offset]):
                    dt, a, digest = call(c, method, p)
                    if sha256(c).hexdigest() != h:
                        raise RuntimeError("input changed")
                    if rep >= 0:
                        results.append((method, rep, slot, dt * 1e-6, a, digest))
            for method, rep, slot, ms, a, key in results:
                if (method, key) not in checks:
                    if len(a.roots) != len(c) - 1 or (
                        method != "proposed" and not np.all(np.isfinite(a.roots))
                    ):
                        checks[method, key] = (math.inf, math.inf, 0, math.inf)
                    else:
                        checks[method, key] = reconstruct(c, a, True)
                n, e, b, u = checks[method, key]
                writer = write(
                    file,
                    writer,
                    dict(
                        case=i,
                        family=family,
                        degree=len(c) - 1,
                        seed=seed,
                        solver=method,
                        rep=rep,
                        slot=slot,
                        ms=ms,
                        detail=a.detail,
                        input_sha256=h,
                        output_sha256=key,
                        N=n,
                        E=e,
                        sampled=u,
                        bits=b,
                        certified_U=a.uniform if method == "proposed" else "",
                        met=int(max(n, e) <= TARGET),
                    ),
                )
            print(
                i,
                family,
                len(c) - 1,
                " ".join(f"{s} {median(x[3] for x in results if x[0]==s):.4g}" for s in methods),
                flush=True,
            )


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--limit", type=int, default=4096)
    args = ap.parse_args()
    args.out.parent.mkdir(exist_ok=True, parents=True)
    run(args.out, args.limit)
