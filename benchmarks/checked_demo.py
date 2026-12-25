"""A deterministic perturbation trap and an optional stricter global check."""
import argparse
import csv
from pathlib import Path
import statistics
import time

import numpy as np

from checked_solve import solve_checked
from recovery import LIBEXT, Library, polynomial


def dense_changes(n, seed, shift):
    """The two *dense* xorshift proposals, before the sparse restart was added."""
    for _ in range(n):
        seed ^= seed >> 12
        seed ^= (seed << 25) % (1 << 64)
        seed ^= seed >> 27
        x = ((seed * 2685821657736338717) % (1 << 64)) >> 11
        delta = (x*2.**-52 - 1.) * 2.**(-shift)
        yield int(((1.+delta)-1.) * 2**53)
    yield 0  # unperturbed leading term


def trap():
    a = np.zeros(321)
    a[[0, 11, 44, 55, 61, 63, 68, 92, 139, 145, 155, 213, 235, 239, 244, 249, 285]] = -1
    a[[13, 24, 25, 29, 37, 64, 65, 90, 100, 102, 152, 192, 219, 260, 297, 309, 320]] = 1
    # These are six exact integer relations. Each sign-symmetric dense
    # change still gives p(1) = p'(1) = 0 despite many distinct offsets.
    for changes in ([1]*321, dense_changes(320, 3141592653, 46), dense_changes(320, 2718281828, 44)):
        values = [int(x)*y for x, y in zip(a, changes)]
        assert len(values) == 321 and sum(values) == sum(k*y for k, y in enumerate(values)) == 0
    return a


def benchmark(path, library, pwpoly, forward=False):
    """Include the verifier and all per-call Python/FFI overhead in the time."""
    seed = 87341
    names = ["real", "complex", "dense-5", "integer-10", "hybrid-5", "square",
             "complex-square", "random-cluster", "littlewood"]
    if forward:
        from accurate import solve_accurate

        def solve(a):
            return solve_accurate(a, library=library)
    else:
        def solve(a):
            return solve_checked(a, library=library, pwpoly=pwpoly, seed=seed)
    path.parent.mkdir(parents=True, exist_ok=True)
    failures = 0
    for name in ("real", "complex", "dense-5"):
        solve(polynomial(name, 512, 0))
    with path.open("w", encoding="utf8", newline="") as dest:
        fields = ("case base n seed repeats median_ms min_ms max_ms method verified_by "
                  "attempts normwise envelope check").split()
        if forward:
            fields.extend(["relative", "max_iterations"])
        writer = csv.DictWriter(dest, fieldnames=fields, lineterminator="\n")
        writer.writeheader()
        for d in [512, 2048, 8192]:
            for name in names:
                a = polynomial(name, d, seed)
                row = dict(case=name, base=d, n=len(a)-1, seed=seed, repeats=3)
                times, outputs = [], []
                try:
                    for _ in range(3):
                        t0 = time.perf_counter_ns()
                        result = solve(a)
                        times.append((time.perf_counter_ns()-t0)/1e6)
                        outputs.append(result)
                    row.update(check="ok", median_ms=statistics.median(times), min_ms=min(times),
                               max_ms=max(times), verified_by=result.verified_by,
                               normwise=max(t.normwise for t in outputs),
                               envelope=max(t.envelope for t in outputs))
                    if forward:
                        row.update(method="+".join(g[2] for g in result.groups),
                                   relative=max(t.relative for t in outputs),
                                   max_iterations=max(g[3] for t in outputs for g in t.groups))
                    else:
                        row.update(method=result.method, attempts=max(t.attempts for t in outputs))
                except ArithmeticError as exc:
                    failures += 1
                    row.update(check=str(exc))
                writer.writerow(row)
                dest.flush()
    print(f"{failures} failed or inconclusive problems.")
    return int(failures > 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library", default=f"build/libpolyroots.{LIBEXT}")
    parser.add_argument("--pwpoly", help="optional path to the compiled pwpoly bridge")
    parser.add_argument("--timings", type=Path, help="benchmark the complete checked API to CSV")
    parser.add_argument("--forward", action="store_true", help="time solve_accurate instead")
    args = parser.parse_args()
    if args.forward and (args.pwpoly or not args.timings):
        parser.error("--forward requires --timings and does not support --pwpoly")
    if args.timings:
        return benchmark(args.timings, args.library, args.pwpoly, args.forward)
    lib = Library(args.library, True)
    for name, a in [("trap", trap()), ("complex", np.r_[0, polynomial("complex", 128, 87341)])]:
        st, _, report, _ = lib.solve(a)
        print(f"{name}  status {st}  retries {report.retries}  max QR {report.max_qr}")
        for tol in ([1e-10, 1e-14] if args.pwpoly else [1e-10]):
            checked = solve_checked(a, library=args.library, pwpoly=args.pwpoly,
                                    seed=7, tolerance=tol)
            print(f"  {tol:g}  {checked.method}  {checked.verified_by}  attempts {checked.attempts}  "
                  f"N <= {checked.normwise:.5g}  E <= {checked.envelope:.5g}")


if __name__ == "__main__":
    raise SystemExit(main())
