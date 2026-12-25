"""Validate and join the matched experiments. Run from the project root."""
import argparse
from collections import Counter, defaultdict
from itertools import chain
from math import inf, isfinite, nextafter
from pathlib import Path
from statistics import geometric_mean, median

from .proposed_study import ARCHIVE, REPEATS, TARGET, reader, write


def require(test, message):
    if not test:
        raise ValueError(message)


def collect(directory, panel, fpr):
    raw = reader(directory / f"proposed_{panel}.csv")
    checks = {}
    for row in chain.from_iterable(
        reader(path) for path in sorted(directory.glob(f"proposed_{panel}_audit_*.csv"))
    ):
        key = tuple(row[f] for f in ("case", "input_sha256", "output_sha256", "storage"))
        require(row["panel"] == panel and key not in checks and int(row["bits"]) >= 384, key)
        checks[key] = row
    events = defaultdict(list)
    for row in raw:
        require(row["panel"] == panel, panel)
        events[int(row["case"]), int(row["workers"]), row["solver"]].append(row)
    seen = set()
    teams = (1, 6) if panel == "dense" else (1,)
    count = dict(small=16, primary=63, stress=181, fresh=72, dense=12)[panel]
    require(len(events) == count * len(teams) * 2, panel)
    for i in range(count):
        for team in teams:
            rec = {}
            for name in ("original", "proposed"):
                group = events[i, team, name]
                require(
                    [int(x["rep"]) for x in group] == list(range(-1, REPEATS[panel])), (panel, i)
                )
                x = group[0]
                for field in (
                    "panel",
                    "case",
                    "family",
                    "parameter",
                    "degree",
                    "workers",
                    "input_sha256",
                ):
                    require(rec.setdefault(field, x[field]) == x[field], (field, i))
                key = tuple(x[f] for f in ("case", "input_sha256", "output_sha256", "storage"))
                seen.add(key)
                check = checks[key]
                require(check["family"] == x["family"] and check["degree"] == x["degree"], key)
                for r in group:
                    require(
                        r["input_sha256"] == key[1]
                        and r["output_sha256"] == key[2]
                        and r["storage"] == key[3]
                        and r["degree"] == x["degree"]
                        and r["family"] == x["family"],
                        i,
                    )
                    require(0 < float(r["ms"]) < float("inf"), i)
                    require(int(r["position"]) == (int(r["rep"]) + (name == "proposed")) % 2, i)
                    for err in ("N", "E"):
                        require(
                            0 <= float(check[err]) <= float(r[err + "_bound"]) <= TARGET, (key, err)
                        )
                    if name == "proposed":
                        require(0 <= float(r["U_bound"]) <= TARGET, key)
                        if panel in ("small", "primary", "fresh"):
                            require(int(check["comparisons"]) == 7 * (int(x["degree"]) + 1), key)
                            require(0 <= float(check["sampled_U"]) <= float(r["U_bound"]), key)
                rec[name + "_ms"] = median(float(r["ms"]) for r in group[1:])
                for field in ("detail", "output_sha256", "storage", "N_bound", "E_bound"):
                    rec[name + "_" + field] = x[field]
                rec[name + "_N"], rec[name + "_E"] = check["N"], check["E"]
            for field in ("proof", "route", "U_bound"):
                rec[field] = x[field]
            rec["sampled_U"] = check["sampled_U"]
            rec["proposed_over_original"] = rec["proposed_ms"] / rec["original_ms"]
            paper = fpr[rec["input_sha256"]] if panel == "primary" else {}
            for field in ("pass", "ms", "N", "E"):
                rec["archived_fpr_" + field] = paper.get(field, "")
            yield rec
    require(seen == set(checks), panel)


def stats(r):
    ratios = [z["proposed_over_original"] for z in r]
    print(
        r[0]["panel"],
        r[0]["workers"],
        len(r),
        "wins",
        sum(t < 1 for t in ratios),
        "range",
        min(int(z["degree"]) for z in r),
        max(int(z["degree"]) for z in r),
    )
    ms = [sum(z[name + "_ms"] for z in r) for name in ("original", "proposed")]
    print(
        "sum ms, ratio, median, gmean, worst",
        *[
            round(x, 5)
            for x in (*ms, ms[1] / ms[0], median(ratios), geometric_mean(ratios), max(ratios))
        ],
    )
    print(
        "N,E,U, sampled U   med/max",
        " ".join(
            f"{field} {median(v):.3g}/{max(v):.3g}"
            for field in (
                "original_N",
                "original_E",
                "proposed_N",
                "proposed_E",
                "U_bound",
                "sampled_U",
            )
            if (v := [float(z[field]) for z in r if z[field]])
        ),
    )
    print(Counter(z["proof"] for z in r))
    if r[0]["panel"] == "primary":
        ok = [z for z in r if z["archived_fpr_pass"] == "1"]
        f = [float(z["archived_fpr_ms"]) for z in ok]
        require(all(isfinite(t) and t > 0 for t in f), "Julia FPR")
        print(
            "FPR",
            len(ok),
            sum(f),
            sum(z["proposed_ms"] for z in ok),
            median(t / z["proposed_ms"] for t, z in zip(f, ok, strict=True)),
        )


def ablation(d, results):
    """Only compare like-for-like paired disk lists, counting six trials."""
    data = reader(d / "proposed_ablation.csv")
    main = [z for z in results if z["panel"] == "dense" and z["workers"] == "1"]
    require(len(data) == 14 * len(main), "ablation count")
    times = []
    for case in main:
        pair = []
        for method in ("paired", "proposed"):
            rows = [z for z in data if z["case"] == case["case"] and z["solver"] == method]
            require([int(z["rep"]) for z in rows] == list(range(-1, 6)), method)
            for z in rows:
                require(int(z["position"]) == (int(z["rep"]) + (method == "proposed")) % 2, z["rep"])
                require(
                    z["input_sha256"] == case["input_sha256"]
                    and z["output_sha256"] == case["proposed_output_sha256"]
                    and z["storage"] == case["proposed_storage"]
                    and (method != "proposed" or z["U_bound"] == case["U_bound"]),
                    "ablation list",
                )
                require(0 < float(z["ms"]) < inf, z["case"])
            pair.append(median(float(z["ms"]) for z in rows[1:]))
        times.append(pair)
    ratios = [y / x for x, y in times]
    print(
        "paired vs proposed",
        *map(sum, zip(*times)),
        "med/min/max",
        median(ratios),
        min(ratios),
        max(ratios),
    )


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, default=ARCHIVE)
    d = ap.parse_args().out
    fpr = {
        z["input_sha256"]: z
        for z in reader(ARCHIVE / "primary_fpr.csv")
        if z["panel"] == "primary"
        and z["method"] == "Julia FPR"
        and float(z["tolerance"]) == TARGET
    }
    require(len(fpr) == 63, "FPR inputs")
    results = []
    for panel in REPEATS:
        group = list(collect(d, panel, fpr))
        results.extend(group)
        for team in sorted({x["workers"] for x in group}):
            stats([z for z in group if z["workers"] == team])
    if (d / "proposed_ablation.csv").exists():
        ablation(d, results)
    writer = None
    with (d / "proposed_summary.csv").open("w", newline="") as f:
        for rec in results:
            writer = write(f, writer, rec)


if __name__ == "__main__":
    main()
