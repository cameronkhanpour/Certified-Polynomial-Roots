"""Matched complete solves and separate independent product audits for the proposed method."""
from __future__ import annotations

import argparse
from collections import defaultdict
import csv
from hashlib import sha256
from pathlib import Path
from statistics import median
from time import perf_counter_ns

import numpy as np

from . import proposed
from .unpaired import solve
from .split.adaptive_study import _digest
from .seeds import FRESH
from .split.tiles_stress import cases as stress

TARGET = 1e-10
ARCHIVE = Path(__file__).resolve().parents[1] / "results" / "certified_roots"
REPEATS = dict(small=10, primary=4, stress=4, dense=4, fresh=4)


def rows(panel):
    if panel == "primary":
        from recovery import polynomial

        families = ("real", "complex", "dense-5", "integer-10", "hybrid-5",
                    "square", "complex-square", "random-cluster", "littlewood")
        for size in (128, 256, 512, 1024, 2048, 4096, 8192):
            for family in families:
                yield family, size, polynomial(family, size, 87341)
    elif panel == "small":
        from recovery import polynomial

        for n in (16, 32, 64, 96):
            for name in ("real", "complex", "littlewood", "integer-10"):
                yield name, n, polynomial(name, n, 61257)
    elif panel == "fresh":
        # Fixed after development. Include all cases, including slow recovery.
        from recovery import polynomial

        families = (
            "real",
            "complex",
            "dense-5",
            "integer-10",
            "hybrid-5",
            "square",
            "complex-square",
            "random-cluster",
            "littlewood",
        )
        for n in (509, 2039, 5003, 10007):
            for trial in range(2):
                for family in families:
                    seed = FRESH[n, trial, family]
                    yield family, seed, polynomial(family, n, seed)
    elif panel == "stress":
        yield from stress()
    else:
        from recovery import polynomial

        for n in (4096, 16384, 65536, 262144, 1_000_000, 1048576):
            seed = 8373 if n >= 2**18 else 361982
            for family in ("real", "complex"):
                yield family, seed, polynomial(family, n, seed)


def call(c, team, solver, info):
    if solver == "proposed":
        return proposed.solve(c, TARGET, workers=team, info=info)
    if solver == "original":
        return solve(c, TARGET, info=info, backend="serial" if team == 1 else "cpu", workers=team)
    raise ValueError(solver)


def write(f, writer, data):
    if writer is None:
        writer = csv.DictWriter(f, fieldnames=list(data), lineterminator="\n")
        writer.writeheader()
    writer.writerow(data)
    f.flush()
    return writer


def timings(out, panel):
    writer = None
    with (out / f"proposed_{panel}.csv").open("w", newline="") as f:
        for key, (family, param, a) in enumerate(rows(panel)):
            c = np.ascontiguousarray(a)
            h = sha256(c).hexdigest()
            for team in (1, 6) if panel == "dense" else (1,):
                times = defaultdict(list)
                seen = {}
                order = ["original", "proposed"]
                for rep in range(-1, REPEATS[panel]):
                    order.reverse()
                    for pos, name in enumerate(order):
                        info = {}
                        t = perf_counter_ns()
                        r = call(c, team, name, info)
                        ms = (perf_counter_ns() - t) * 1e-6
                        if (
                            len(r.roots) != len(c) - 1
                            or not 0 <= r.normwise <= TARGET
                            or not 0 <= r.envelope <= TARGET
                            or sha256(c).hexdigest() != h
                        ):
                            raise ArithmeticError((family, key, name, "contract failure"))
                        if name == "proposed" and not 0 <= r.uniform <= TARGET:
                            raise ArithmeticError("scale bound")
                        storage, digest = _digest(r)
                        if seen.setdefault(name, digest) != digest:
                            raise ArithmeticError((family, key, name, "inconsistent outputs"))
                        rec = dict(
                            panel=panel,
                            case=key,
                            family=family,
                            parameter=param,
                            degree=len(c) - 1,
                            input_sha256=h,
                            workers=team,
                            solver=name,
                            rep=rep,
                            position=pos,
                            ms=ms,
                            detail=r.detail,
                            route=info.get("route", info.get("used", "")),
                            first=info.get("candidate", ""),
                            storage=storage,
                            output_sha256=digest,
                            N_bound=r.normwise,
                            E_bound=r.envelope,
                            U_bound=getattr(r, "uniform", ""),
                            proof=getattr(r, "proof", ""),
                            factor=getattr(r, "factor", ""),
                            relative=r.relative,
                        )
                        writer = write(f, writer, rec)
                        if rep >= 0:
                            times[name].append(ms)
                        del r
                print(
                    panel,
                    key,
                    family,
                    len(c) - 1,
                    team,
                    *[round(median(times[s]), 5) for s in ("original", "proposed")],
                    flush=True,
                )


def reader(path):
    with path.open(newline="", encoding="utf-8") as f:
        return list(csv.DictReader(f))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("panel", nargs="+", choices=list(REPEATS))
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    for panel in args.panel:
        timings(args.out, panel)


if __name__ == "__main__":
    main()
