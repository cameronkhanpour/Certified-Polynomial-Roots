"""Complete solves with detected overlap, misses included and checked."""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from pathlib import Path
from statistics import median
from time import perf_counter_ns

import numpy as np
from recovery import polynomial
from . import arcs, overlap, proposed
from .orbit_study import digest
from .proposed_audit import reconstruct
from .proposed_study import TARGET, reader, write


def example(s, f):
    if f in ("witness", "phase", "two-edge"):
        a = np.zeros(s + 1, complex if f == "phase" else float)
        a[[0, 1, -1]] = [1, 0.25, 1]
        if f == "phase":
            a[1], a[-2], a[-1] = 0.125j, 0.125, -1j
        if f == "two-edge":
            a[1:4] = [0.0625, 0.03125, -0.09375]
            a[-4:-1] = [0.125, 0, -0.0625]
        return a
    rng = np.random.default_rng(711273 + s)

    def vals(k):
        if f == "wave":
            return rng.choice([1, -1, 1j, -1j], k)
        return rng.choice([1.0, -1.0], k)

    if f in ("real", "complex"):
        return polynomial(f, s * s - 1, 711273 + s)
    g = vals(2 * s)
    h = vals(s - 1)
    g[s:] *= 0.5 if f != "cancel" else 1.0
    c = np.zeros((s, s), dtype=g.dtype)
    c[:-1] = h[:, None] * g[:s]
    c[1:] += h[:, None] * g[s:]
    if f == "noisy":
        c += rng.uniform(-1.0, 1.0, c.shape) * 2.0**-42
    if f == "corrupt":
        c[s // 2, s // 2] += 2.0**-15
    return c.ravel()


def cases(method):
    if method == "arcs":
        for n in (4096, 16384, 65536, 262144, 1048576):
            for f in ("witness", "phase", "two-edge"):
                yield n, f
        return
    for s in (32, 64, 128, 256, 512, 1024):
        for f in ("sign", "wave", "cancel", "noisy", "corrupt", "real", "complex"):
            yield s, f


def alternative_solver(method):
    return {"overlap": overlap.solve, "arcs": arcs.solve}[method]


def timings(out, method):
    writer = None
    with (out / f"{method}_times.csv").open("w", newline="") as file:
        for i, (s, f) in enumerate(cases(method)):
            x = example(s, f)
            h = sha256(x).hexdigest()
            hashes = {}
            accepted = False
            times = {"proposed": [], method: []}
            for rep in range(-1, 4):
                for pos, name in enumerate(list(times)[:: (-1 if (i + rep) % 2 else 1)]):
                    solver = proposed.solve if name == "proposed" else alternative_solver(method)
                    start = perf_counter_ns()
                    a = solver(x, TARGET)
                    ms = (perf_counter_ns() - start) * 1.0e-6
                    d = digest(a)
                    if (
                        sha256(x).hexdigest() != h
                        or hashes.setdefault(name, d) != d
                        or not 0 <= a.uniform <= TARGET
                        or len(a.roots) != len(x) - 1
                    ):
                        raise ArithmeticError((name, s, f))
                    rpt = a.report if a.detail == "roots-" + method else None
                    if name == method:
                        accepted = rpt is not None
                    writer = write(
                        file,
                        writer,
                        dict(
                            case=i,
                            family=f,
                            degree=len(x) - 1,
                            width=s if method == "overlap" else (rpt.width if rpt else ""),
                            input_sha256=h,
                            solver=name,
                            rep=rep,
                            position=pos,
                            ms=ms,
                            detail=a.detail,
                            output_sha256=d,
                            U=a.uniform,
                            model=getattr(rpt, "model_bound", ""),
                            factor_bits=getattr(rpt, "factor_bits", ""),
                            expansion=getattr(rpt, "expansion", ""),
                            **(
                                {
                                    key: getattr(rpt, key, "")
                                    for key in ("chunk", "orders", "limbs", "native")
                                }
                                if method == "arcs"
                                else {}
                            ),
                        ),
                    )
                    if rep >= 0:
                        times[name].append(ms)
                    del a
            b, y = map(median, times.values())
            print(i, f, s, round(b, 3), round(y, 3), round(b / y, 3), accepted, flush=True)


def audit_one(task):
    method, i, s, f, rec = task
    x = example(s, f)
    h = sha256(x).hexdigest()
    checked = {}
    data = []
    for solver, fn in (("proposed", proposed.solve), (method, alternative_solver(method))):
        a = fn(x, TARGET)
        key = digest(a)
        runs = [u for u in rec if u["solver"] == solver]
        if len(runs) != 5 or any(
            u["input_sha256"] != h or u["output_sha256"] != key or float(u["U"]) != a.uniform
            for u in runs
        ):
            raise AssertionError("audit and timing disagree")
        if key not in checked:
            checked[key] = reconstruct(x, a, len(x) <= 4097)
        n, e, b, u = checked[key]
        if max(n, e, u or 0) > a.uniform:
            raise ArithmeticError((i, solver))
        data.append(
            dict(
                case=i,
                solver=solver,
                family=f,
                degree=len(x) - 1,
                input_sha256=h,
                output_sha256=key,
                ms=median(float(r["ms"]) for r in runs[1:]),
                detail=a.detail,
                U=a.uniform,
                N=n,
                E=e,
                bits=b,
                sampled=u,
            )
        )
        del a
    print(i, f, s, n, e, b, flush=True)
    return data


def audit(out, workers, method):
    rows = reader(out / f"{method}_times.csv")
    tasks = [
        (method, i, s, f, [u for u in rows if int(u["case"]) == i])
        for i, (s, f) in enumerate(cases(method))
    ]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        results = list(pool.map(audit_one, reversed(tasks)))
    with (out / f"{method}_audit.csv").open("w", newline="") as file:
        writer = None
        for pair in reversed(results):
            for row in pair:
                writer = write(file, writer, row)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--audit", action="store_true")
    ap.add_argument("--workers", type=int, default=1)
    ap.add_argument("--method", choices=("overlap", "arcs"), default="overlap")
    args = ap.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    if args.audit:
        audit(args.out, args.workers, args.method)
    else:
        timings(args.out, args.method)
