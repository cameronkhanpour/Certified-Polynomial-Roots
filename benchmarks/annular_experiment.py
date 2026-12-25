"""Exercise the independent solver, including searches with no initial guesses.

Timings include obtaining a checked answer. The additional reconstruction
from the returned dyadics is outside the timer.
"""
import argparse
import csv
from dataclasses import asdict
import math
from pathlib import Path
from time import perf_counter_ns

from flint import acb, acb_poly, arb, ctx

from annular import solve_annular, solve_hybrid
from checked_demo import trap
from perturbation import families, binomial
from recovery import polynomial
from verify_roots import _interleave, _envelope_bounds, _hull, _upper


def reconstruct(a, roots, bits):
    """Verify independently, retaining every bit of each reported root."""
    offset = next(i for i, x in enumerate(a) if x)
    if len(roots) != len(a)-1 or sum(z.is_zero() for z in roots) != offset:
        raise ArithmeticError("degree or origin count mismatch")
    a = list(map(complex, a[offset:]))
    z = [u for u in roots if not u.is_zero()]
    if not z:
        return 0., 0., 0
    hull = _hull(a)
    order = _interleave(sorted(range(len(z)), key=lambda k: float(z[k].arg())))
    for p in (256, 512, 1024, 2048, 4096):
        with ctx.workprec(p):
            poly = acb_poly(a)
            prod = acb_poly.from_roots([z[k] for k in order])
            diff = prod*poly[len(z)] - poly
            norm = arb(0)
            err = arb(0)
            worst = arb(0)
            for j, weight in enumerate(_envelope_bounds(poly, hull)):
                d = diff[j]
                if not weight > 0 or not d.is_finite() or not d.rad() < weight*arb((1, -bits-30)):
                    break
                norm += poly[j].abs_lower()**2
                err += d.abs_upper()**2
                worst = max(worst, (d.abs_upper()/weight).upper())
            else:
                return _upper((err.upper()/norm.lower()).sqrt()), _upper(worst), p
    raise ArithmeticError("independent reconstruction inconclusive")


def cases():
    for name, a in families():
        yield name, a, "annular", 34
    yield "trap", trap(), "annular", 34
    for name in ("square complex-square thick mignotte full-range cube integer-10 "
                 "gaussian-square chebyshev littlewood wild dynamic dense-10 "
                 "split-square random-cluster").split():
        yield name, polynomial(name, 128, 5819), "annular", 34
    for n in [64, 128, 256, 512, 1024, 2048]:
        for name in ("unity", "real", "complex"):
            yield name, polynomial(name, n, 5819), "annular", 34
    for name, a in [("linear", [-1j, 1]), ("axis", [1, 0, 1]), ("double", binomial(2)),
                    ("unity", [-1]+[0]*7+[1]), ("repeated", binomial(8)),
                    ("complex", polynomial("complex", 8, 5819)),
                    ("mignotte", polynomial("mignotte", 12, 5819))]:
        yield name, a, "subdivision", 34
    yield "double", binomial(2), "annular", 78
    for name, a in [("overflow", [1e300, 1e-300]), ("underflow", [1e-300, 1e300]),
                    ("both", [0., 0., 1e-300, 1e300, 1e-300]),
                    ("ordinary", polynomial("real", 512, 5819))]:
        yield name, a, "hybrid", 34


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("build/annular.csv"))
    args = parser.parse_args()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    seed = 42
    failures = 0
    solve_annular([-1, 0, 1], seed=seed)
    with args.output.open("w", encoding="utf-8", newline="") as f:
        fields = ("case n algorithm bits seed span ms method trials bands charts direct models "
                  "cells deep scouts accepted duplicates bound normwise envelope verify_bits check").split()
        writer = csv.DictWriter(f, fieldnames=fields, lineterminator="\n")
        writer.writeheader()
        for name, a, mode, bits in cases():
            span = 4 if mode == "subdivision" else 16
            row = dict(case=name, n=len(a)-1, algorithm=mode, bits=bits, seed=seed, span=span)
            try:
                start = perf_counter_ns()
                if mode == "hybrid":
                    r = solve_hybrid(a, bits=bits, seed=seed)
                else:
                    r = solve_annular(a, bits=bits, seed=seed, span=span, scout=mode != "subdivision")
                row["ms"] = (perf_counter_ns()-start)/1e6
                row["method"] = r.method if mode == "hybrid" else "annular"
                ann = r.annular if mode == "hybrid" else r
                if ann is not None:
                    row.update(asdict(ann.stats))
                row["bound"] = max(_upper(r.normwise), _upper(r.envelope))
                row["normwise"], row["envelope"], row["verify_bits"] = reconstruct(a, r.roots, bits)
                if not max(row["bound"], row["normwise"], row["envelope"]) <= 2.**-bits:
                    raise ArithmeticError("exceeded target")
                row["check"] = "ok"
            except (ArithmeticError, ValueError) as exc:
                row["check"] = str(exc)
                failures += 1
            writer.writerow(row)
            f.flush()
            print(mode, name, row["n"], row["check"], round(row.get("ms", math.nan), 3), "ms")
    return int(failures > 0)


if __name__ == "__main__":
    raise SystemExit(main())
