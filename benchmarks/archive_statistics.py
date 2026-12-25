"""Summarize saved measurements. No calls to the solver or a timer."""
import csv
from collections import defaultdict
from math import inf, log
from pathlib import Path
from statistics import median, quantiles

DATA = Path(__file__).resolve().parent / "results" / "certified_roots"


def read(name):
    with (DATA / (name + ".csv")).open(newline="") as stream:
        yield from csv.DictReader(stream)


def profiles(name, field):
    # Include every attempted input, including failures and timeouts.
    # Exclude the separate six-worker experiment and the large extension.
    per_case = defaultdict(lambda: defaultdict(list))
    for row in read(name):
        if row["solver"] == "proposed6" or int(row["degree"]) > 16384:
            continue
        per_case[row["case"]][row["solver"]].append(row)
    ratios = defaultdict(list)
    for case, calls in per_case.items():
        times = {solver: median(float(r["ms"]) for r in runs)
                 for solver, runs in calls.items() if all(r[field] == "1" for r in runs)}
        if not times:
            raise ValueError(f"No qualifying solver on case {case}")
        best = min(times.values())
        for solver in calls:
            ratios[solver].append(times.get(solver, inf) / best)
    print(name, "solver, attempted, within 1, 2, 10, 100, total passing")
    for solver, values in sorted(ratios.items()):
        print(solver, len(values), *(sum(v <= x for v in values) for x in (1, 2, 10, 100)),
              sum(v < inf for v in values))


def dispersion(panel):
    calls = defaultdict(list)
    for r in read("proposed_" + panel):
        if int(r["rep"]) >= 0:
            key = (r["solver"], r["workers"], r["family"], int(r["degree"]), r["case"])
            calls[key].append(float(r["ms"]))
    iqr = defaultdict(list)
    dense = defaultdict(list)
    for (solver, workers, family, n, case), times in calls.items():
        q1, mid, q3 = quantiles(times, n=4, method="inclusive")
        iqr[solver, workers].append(100 * (q3 - q1) / mid)
        if panel == "dense" and solver == "proposed":
            dense[workers, family].append((n, mid))
    for key, values in sorted(iqr.items()):
        print(panel, *key, "median and maximum relative IQR (%)", median(values), max(values))
    for key, values in sorted(dense.items()):
        v = sorted(values)
        print(panel, *key, "local growth exponents",
              *(log(b/a)/log(m/n) for (n, a), (m, b) in zip(v, v[1:])))


if __name__ == "__main__":
    profiles("simax_comparison", "met")
    profiles("applications_study", "pass_NE")
    for panel in ("small", "primary", "fresh", "stress", "dense"):
        dispersion(panel)
