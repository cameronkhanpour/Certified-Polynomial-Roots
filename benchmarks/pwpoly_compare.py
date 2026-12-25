"""Optional pwpoly comparison and finite-grid numerical fallback.

The C adapter is deliberately separate from the native solver.
The two calls solve different tasks. The adaptive one asks for relative
clusters of the original input, the fixed-budget one tries to isolate the
roots of an exact finite-grid perturbation. The independent check uses the
original coefficients for both.
"""
import argparse
import csv
import ctypes as ct
import json
import os
from pathlib import Path
import random
import statistics
import subprocess
import sys
import time

import numpy as np

from perturbation import grid_plan
from recovery import check, polynomial, LIBEXT


class PiecewiseSolver:
    def __init__(self, path):
        self.dirs = []
        if os.name == "nt":
            for d in os.environ.get("PWPOLY_DLL_DIRS", "").split(os.pathsep):
                if d:
                    self.dirs.append(os.add_dll_directory(str(Path(d).resolve())))
        self.lib = ct.CDLL(str(Path(path).resolve()))
        self.solve = self.lib.polyroots_pwpoly
        i, p = ct.c_int, ct.c_void_p
        self.solve.argtypes = [i, p, p, i, i, i, p, p, p, p, p]
        self.solve.restype = i

    def attempt(self, a, budget, seed, bits=52, mode="all", *, accuracy=53):
        """With budget zero, request clusters at the given accuracy in bits.

        For positive budgets, bits controls the input perturbation instead.
        The fixed-budget isolation routine ignores the cluster accuracy.
        """
        x = np.ascontiguousarray(a, dtype=np.complex128)
        n = len(x) - 1
        if not 0 <= budget < (1 << 30) or not 1 <= bits <= 160:
            raise ValueError("invalid isolation or perturbation budget")
        if not isinstance(accuracy, int) or not 1 <= accuracy < (1 << 31):
            raise ValueError("expected a positive 32-bit cluster accuracy")
        if x.ndim != 1 or n < 1 or not x[0] or not x[-1] or not np.all(np.isfinite(x)):
            raise ValueError("strip exact zeros and supply the true degree")
        outputs = np.empty(n, np.complex128)
        count, pieces, work, radius = ct.c_int(), ct.c_int(), ct.c_int(), ct.c_double()
        offsets, shift, perturbed = None, 0, 0
        start = time.perf_counter_ns()
        if budget:
            groups, width = grid_plan(x, mode)
            perturbed = sum(map(len, groups))
            grid = 1 << width
            shift = bits + width
            rng = random.SystemRandom() if seed is None else random.Random(seed)
            noise = np.zeros(n, np.int64)
            for group in groups:
                noise[group] = 2 * rng.randrange(grid) - grid
            offsets = noise.ctypes.data
        rc = self.solve(n, x.ctypes.data, offsets, shift, budget, accuracy,
                        outputs.ctypes.data, ct.byref(count), ct.byref(pieces),
                        ct.byref(work), ct.byref(radius))
        ms = (time.perf_counter_ns() - start) / 1e6
        result = dict(status=rc, found=count.value, pieces=pieces.value,
                      last_m=work.value, perturbed=perturbed, max_radius_ratio=radius.value, ms=ms)
        return outputs[:count.value], result


def run_case(args):
    solver = PiecewiseSolver(args.library)
    a = polynomial(args.case, args.size, args.seed)
    budget = args.budget
    times, records = [], []
    for _ in range(args.repeat):
        roots, data = solver.attempt(a, budget, args.seed, args.bits, args.support,
                                     accuracy=args.accuracy)
        times.append(data.pop("ms"))
        data.update(check(a, roots, data["status"]))
        records.append(data)
    worst = max(records, key=lambda d: (d["check"] != "ok", d.get("envelope", 0)))
    for key in ("normwise", "envelope"):
        if key in worst:
            worst[key] = max(r[key] for r in records)
    worst.update(median_ms=statistics.median(times), min_ms=min(times), max_ms=max(times))
    return worst


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library", default=f"build/pwbridge.{LIBEXT}")
    parser.add_argument("--sizes", default="128,512")
    parser.add_argument("--cases", default="real,complex,dense-5,integer-10,square,hybrid-5")
    parser.add_argument("--budgets", default="0,40", help="0 for adaptive relative approximation")
    parser.add_argument("--bits", type=int, default=52, help="perturbation radius for fixed budgets is 2^-bits")
    parser.add_argument("--accuracy", type=int, default=53, help="relative cluster target in bits for budget 0")
    parser.add_argument("--support", choices=("all", "hull", "grouped", "three", "two"), default="all")
    parser.add_argument("--seed", type=int, default=87341)
    parser.add_argument("--repeat", type=int, default=1)
    parser.add_argument("--timeout", type=float, default=120, help="seconds per case and mode")
    parser.add_argument("--output", type=Path, default=Path("build/pwpoly.csv"))
    parser.add_argument("--worker", nargs=3, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.worker:
        args.case, d, m = args.worker
        args.size, args.budget = int(d), int(m)
        print("RESULT " + json.dumps(run_case(args)))
        return 0

    fields = ("case base n seed budget bits accuracy support repeats status median_ms min_ms max_ms "
              "found pieces last_m perturbed max_radius_ratio check normwise envelope width bits_check")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    errors = 0
    with args.output.open("w", encoding="utf8", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=fields.split(), lineterminator="\n")
        writer.writeheader()
        for d in map(int, args.sizes.split(",")):
            for name in args.cases.split(","):
                for budget in map(int, args.budgets.split(",")):
                    row = dict(case=name, base=d, n=len(polynomial(name, d, args.seed))-1,
                               seed=args.seed, budget=budget, bits=args.bits if budget else "",
                               accuracy="" if budget else args.accuracy,
                               support=args.support if budget else "",
                               repeats=args.repeat)
                    cmd = [sys.executable, __file__, *sys.argv[1:], "--worker", name, str(d), str(budget)]
                    try:
                        run = subprocess.run(cmd, capture_output=True, text=True, timeout=args.timeout)
                        lines = [s[7:] for s in run.stdout.splitlines() if s.startswith("RESULT ")]
                        if not lines or run.returncode:
                            print(run.stderr[-400:], file=sys.stderr)
                            row.update(check="worker-failed", status=run.returncode)
                        else:
                            data = json.loads(lines[-1])
                            data["bits_check"] = data.pop("bits", "")
                            row.update(data)
                    except subprocess.TimeoutExpired:
                        row["check"] = "timeout"
                    errors += row["check"] != "ok"
                    writer.writerow(row)
                    f.flush()
                    print(name, d, budget, row["check"], row.get("median_ms", ""), flush=True)
    return int(bool(errors))


if __name__ == "__main__":
    sys.exit(main())
