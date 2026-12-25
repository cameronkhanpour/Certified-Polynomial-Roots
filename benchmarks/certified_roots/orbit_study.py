"""Time complete, automatically recognized solves. Reconstruct in a separate pass."""
import argparse
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
from statistics import median
from time import perf_counter_ns

import numpy as np

from . import orbits, proposed
from .proposed_study import TARGET, reader, write
from .proposed_audit import reconstruct


def cases():
    for n in (4096, 65536, 1000000):
        for family, val in (("unity", -1.0), ("binomial", 1 + 2j)):
            c = np.zeros(n + 1, dtype=type(val))
            c[0], c[-1] = val, 1
            yield family, n, c
    for k in (32, 64, 128, 256, 512, 1024):
        for family, choices in (("sign", [-1.0, 1.0]), ("phase", [-1, 1, 1j, -1j])):
            x, y = (np.random.default_rng(seed + k).choice(choices, k) for seed in (3000, 1000))
            yield family, k, np.kron(x, y)


def solve(c, name):
    if name == "proposed":
        return proposed.solve(c, TARGET)
    if name in ("orbits", "auto"):
        a = orbits.solve(
            c, TARGET, require=True, expansion="auto" if name == "auto" else "additive"
        )
        if not a.report.native:
            raise RuntimeError("compile with python -m certified_roots.split.build --orbits")
        return a
    raise ValueError(name)


def digest(a):
    h = sha256()
    roots = a.roots
    if isinstance(roots, orbits.Points):
        h.update(roots.storage)
        h.update(str(roots.shifts).encode())
    elif hasattr(roots, "coords") and isinstance(roots.coords, np.ndarray):
        h.update(roots.coords)
        h.update(str((roots.p, roots.scales)).encode())
    else:
        from .split.adaptive_study import _digest

        return _digest(a)[1]
    for z in roots.first:
        h.update(str((z.real.man_exp(), z.imag.man_exp())).encode())
    return h.hexdigest()


def timings(out, auto=False):
    engine = "auto" if auto else "orbits"
    writer = None
    with (out / ("orbit_auto.csv" if auto else "orbit_times.csv")).open("w", newline="") as f:
        for i, (family, s, c) in enumerate(cases()):
            h = sha256(c).hexdigest()
            times = defaultdict(list)
            hashes = {}
            for rep in range(-1, 6):
                order = ["proposed", engine]
                if rep % 2:
                    order.reverse()
                for name in order:
                    t = perf_counter_ns()
                    a = solve(c, name)
                    ms = (perf_counter_ns() - t) * 1e-6
                    dh = digest(a)
                    if (
                        sha256(c).hexdigest() != h
                        or hashes.setdefault(name, dh) != dh
                        or len(a.roots) != len(c) - 1
                        or not 0 <= a.uniform <= TARGET
                    ):
                        raise ArithmeticError((name, family, s))
                    p = a.report.plan if name == engine else None
                    if p is not None and p.width != s:
                        raise ArithmeticError((s, p.width))
                    writer = write(
                        f,
                        writer,
                        dict(
                            case=i,
                            family=family,
                            stride=s,
                            degree=len(c) - 1,
                            solver=name,
                            rep=rep,
                            ms=ms,
                            input_sha256=h,
                            output_sha256=dh,
                            method=a.report.expansion if auto and p else a.detail,
                            U=a.uniform,
                            orders=p.orders if p and a.report.expansion == "additive" else "",
                            chunk=p.chunk if p and a.report.expansion == "additive" else "",
                            adds=a.report.scalar_additions if p else "",
                        ),
                    )
                    if rep >= 0:
                        times[name].append(ms)
                    del a
            x, y = (median(times[k]) for k in ("proposed", engine))
            print(i, family, s, x, y, x / y, flush=True)


def audit(out, name):
    writer = None
    data = reader(out / "orbit_times.csv")
    with (out / f"orbit_check_{name}.csv").open("w", newline="") as f:
        for i, (family, s, c) in enumerate(cases()):
            a = solve(c, name)
            h = sha256(c).hexdigest()
            dh = digest(a)
            calls = [x for x in data if x["case"] == str(i) and x["solver"] == name]
            if len(calls) != 7 or any(
                x["input_sha256"] != h or x["output_sha256"] != dh or float(x["U"]) != a.uniform
                for x in calls
            ):
                raise ArithmeticError("different answer")
            # Compare the native expansion with arbitrary-precision signed additions.
            if name == "orbits":
                ref = orbits.solve(c, TARGET, require=True, native=False)
                if digest(ref) != dh:
                    raise ArithmeticError("native disagreement")
                del ref
            n, e, bits, sampled = reconstruct(c, a, len(c) <= 4097)
            writer = write(
                f,
                writer,
                dict(
                    case=i,
                    solver=name,
                    family=family,
                    degree=len(c) - 1,
                    input_sha256=h,
                    output_sha256=dh,
                    ms=median(float(x["ms"]) for x in calls[1:]),
                    U=a.uniform,
                    N=n,
                    E=e,
                    bits=bits,
                    sampled=sampled,
                ),
            )
            print(name, i, family, s, n, e, bits, flush=True)
            del a


def lifts(out):
    """Compare just anchor preparation and expansion on identical high roots."""
    from .split import blocks
    from math import frexp, ldexp

    b = 1 - frexp(TARGET)[1]
    old, new = blocks._native(), orbits._kernel()
    if not (old and new):
        raise RuntimeError("both native kernels are required")
    writer = None
    with (out / "orbit_lifts.csv").open("w", newline="") as f:
        for i, (family, s, c) in enumerate(cases()):
            _, h = orbits._check(c, s)
            top = orbits.solve_select(h, ldexp(1.0, -b - 3), uniform=True).dyadic_roots()
            p = orbits.plan(len(c) - 1, s, b)
            assert p.fraction == 120
            hashes = {}
            times = defaultdict(list)
            for rep in range(-1, 10):
                for name in ("binary", "add") if rep % 2 else ("add", "binary"):
                    t = perf_counter_ns()
                    if name == "binary":
                        data, scales, kind = blocks._lift(top, s, 100, old, False)
                        assert kind == "native100"
                    else:
                        ans = orbits._emit([], top, p, new)
                        data, scales = ans.storage, ans.shifts
                    ms = (perf_counter_ns() - t) * 1e-6
                    key = sha256(data).hexdigest() + str(scales)
                    if hashes.setdefault(name, key) != key:
                        raise ArithmeticError("unstable expansion")
                    if name == "add":
                        del ans
                    del data
                    writer = write(
                        f,
                        writer,
                        dict(
                            case=i,
                            family=family,
                            degree=len(c) - 1,
                            stride=s,
                            method=name,
                            fraction=100 if name == "binary" else p.fraction,
                            rep=rep,
                            ms=ms,
                        ),
                    )
                    if rep >= 0:
                        times[name].append(ms)
            x, y = (median(times[k]) for k in ("binary", "add"))
            print(i, family, s, x, y, x / y, flush=True)


def _auto_case(task):
    """Reuse the earlier interval audit only for byte-identical outputs."""
    i, out = task
    baseline = reader(out / "orbit_check_proposed.csv")[i]
    calls = [x for x in reader(out / "orbit_auto.csv") if int(x["case"]) == i]
    family, _, c = next(case for j, case in enumerate(cases()) if j == i)
    a = solve(c, "auto")
    h, dh = sha256(c).hexdigest(), digest(a)
    for solver, r, expected in (
        ("proposed", baseline, baseline["output_sha256"]),
        ("auto", {"U": a.uniform}, dh),
    ):
        selected = [x for x in calls if x["solver"] == solver]
        if len(selected) != 7 or any(
            x["input_sha256"] != h
            or x["output_sha256"] != expected
            or float(x["U"]) != float(r["U"])
            for x in selected
        ):
            raise ArithmeticError("different output")
    if a.report.expansion == "additive":
        ref = reader(out / "orbit_check_orbits.csv")[i]
        if ref["input_sha256"] != h or ref["output_sha256"] != dh or float(ref["U"]) != a.uniform:
            raise ArithmeticError("changed additive output")
        n, e, bits, sampled = (ref[k] for k in ("N", "E", "bits", "sampled"))
    else:
        n, e, bits, sampled = reconstruct(c, a, len(c) <= 4097)
    print("auto", i, family, len(c) - 1, n, e, bits, flush=True)
    return dict(
        case=i,
        solver="auto",
        family=family,
        degree=len(c) - 1,
        input_sha256=h,
        output_sha256=dh,
        ms=median(float(x["ms"]) for x in selected[1:]),
        U=a.uniform,
        N=n,
        E=e,
        bits=bits,
        sampled=sampled,
        method=a.report.expansion,
    )


def audit_auto(out, workers):
    from concurrent.futures import ProcessPoolExecutor

    writer = None
    with ProcessPoolExecutor(max_workers=workers) as pool:
        tasks = [(i, out) for i in reversed(range(len(reader(out / "orbit_check_proposed.csv"))))]
        rows = sorted(pool.map(_auto_case, tasks), key=lambda row: row["case"])
        with (out / "orbit_check_auto.csv").open("w", newline="") as f:
            for row in rows:
                writer = write(f, writer, row)


def evidence(out):
    """Check all archived matches, including alternation, audit digests and counts."""
    lift_data = reader(out / "orbit_lifts.csv")
    base = reader(out / "orbit_check_proposed.csv")
    for method in ("orbits", "auto"):
        comp = reader(out / f"orbit_check_{method}.csv")
        data = reader(out / ("orbit_auto.csv" if method == "auto" else "orbit_times.csv"))
        ratios = []
        kernels = []
        if len(data) != 18 * 14 or len(base) != 18 or len(comp) != 18 or len(lift_data) != 18 * 22:
            raise ArithmeticError("unexpected panel size")
        for i, (family, s, c) in enumerate(cases()):
            calls = [r for r in data if int(r["case"]) == i]
            expected = [
                x
                for j in range(-1, 6)
                for x in ((method, "proposed") if j % 2 else ("proposed", method))
            ]
            if [x["solver"] for x in calls] != expected:
                raise ArithmeticError("unexpected order")
            h = sha256(c).hexdigest()
            ms = []
            for name, check in (("proposed", base[i]), (method, comp[i])):
                rows = [r for r in calls if r["solver"] == name]
                if (
                    [int(r["rep"]) for r in rows] != list(range(-1, 6))
                    or check["input_sha256"] != h
                    or check["solver"] != name
                    or any(
                        r["input_sha256"] != h
                        or r["output_sha256"] != check["output_sha256"]
                        or float(r["U"]) != float(check["U"])
                        or r["family"] != family
                        or int(r["degree"]) != len(c) - 1
                        or int(r["stride"]) != s
                        or not float(r["ms"]) > 0
                        for r in rows
                    )
                ):
                    raise ArithmeticError((name, i, "failed match"))
                if not all(
                    0 <= float(check[k]) <= float(check["U"]) <= TARGET
                    for k in ("N", "E", "sampled")
                    if check[k]
                ):
                    raise ArithmeticError((name, i, "accuracy"))
                ms.append(median(float(r["ms"]) for r in rows[1:]))
            ratios.append(ms[0] / ms[1])
            times = []
            for name in ("binary", "add"):
                rows = [r for r in lift_data if int(r["case"]) == i and r["method"] == name]
                if [int(r["rep"]) for r in rows] != list(range(-1, 10)):
                    raise ArithmeticError("incomplete kernel panel")
                times.append(median(float(r["ms"]) for r in rows[1:]))
            kernels.append(times[0] / times[1])
        print(
            method,
            "median speedups relative to the proposed method on blocks and binomials",
            median(ratios[6:]),
            median(ratios[:6]),
            "maximum N and E",
            *(max(float(u[k]) for u in comp) for k in ("N", "E")),
        )
    print("median binary/additive expansion ratios", median(kernels[6:]), median(kernels[:6]))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, required=True)
    group = ap.add_mutually_exclusive_group()
    group.add_argument("--audit", choices=("proposed", "orbits", "auto"))
    ap.add_argument("--workers", type=int, default=1, help="processes for the auto audit")
    group.add_argument("--lifts", action="store_true")
    group.add_argument("--auto", action="store_true")
    group.add_argument("--verify", action="store_true")
    args = ap.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    if args.verify:
        evidence(args.out)
    elif args.lifts:
        lifts(args.out)
    elif args.audit == "auto":
        audit_auto(args.out, args.workers)
    elif args.audit:
        audit(args.out, args.audit)
    else:
        timings(args.out, args.auto)


if __name__ == "__main__":
    main()
