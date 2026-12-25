"""Isolate the incremental cost of the all-scale guarantee on matched dense inputs."""
from __future__ import annotations

import argparse
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
from statistics import median
from time import perf_counter_ns

import numpy as np

from . import proposed
from .proposed_study import TARGET, _digest, reader, rows, write
from .split import solve


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, required=True)
    out = ap.parse_args().out
    main_run = {
        x["case"]: x
        for x in reader(out / "proposed_dense.csv")
        if x["solver"] == "proposed" and x["workers"] == "1"
    }
    writer = None
    with (out / "proposed_ablation.csv").open("w", newline="") as f:
        for i, (family, seed, c) in enumerate(rows("dense")):
            x = main_run[str(i)]
            a = np.ascontiguousarray(c)
            h = sha256(a).hexdigest()
            if h != x["input_sha256"]:
                raise ValueError("input mismatch")
            times = defaultdict(list)
            for rep in range(-1, 6):
                order = ["paired", "proposed"]
                if rep % 2:
                    order.reverse()
                for pos, name in enumerate(order):
                    info = {}
                    t = perf_counter_ns()
                    if name == "proposed":
                        r = proposed.solve(a, TARGET, workers=1, info=info)
                    else:
                        r = solve(
                            a,
                            TARGET,
                            mode="adaptive",
                            edge_fit=True,
                            paired=True,
                            fill_gaps=True,
                            backend="serial",
                            workers=1,
                            info=info,
                        )
                    ms = (perf_counter_ns() - t) * 1e-6
                    storage, digest = _digest(r)
                    if (
                        sha256(a).hexdigest() != h
                        or digest != x["output_sha256"]
                        or storage != x["storage"]
                        or r.detail != "roots-paired"
                        or not 0 <= max(r.envelope, r.normwise) <= TARGET
                    ):
                        raise ArithmeticError((i, name, "paired list"))
                    if name == "proposed" and not r.uniform == float(x["U_bound"]):
                        raise ArithmeticError("uniform certificate")
                    writer = write(
                        f,
                        writer,
                        dict(
                            case=i,
                            family=family,
                            degree=len(c) - 1,
                            seed=seed,
                            solver=name,
                            rep=rep,
                            position=pos,
                            ms=ms,
                            input_sha256=h,
                            output_sha256=digest,
                            storage=storage,
                            N_bound=r.normwise,
                            E_bound=r.envelope,
                            U_bound=getattr(r, "uniform", ""),
                        ),
                    )
                    if rep >= 0:
                        times[name].append(ms)
                    del r
            p, u = (median(times[k]) for k in ("paired", "proposed"))
            print(i, family, len(a) - 1, p, u, u / p, flush=True)


if __name__ == "__main__":
    main()
