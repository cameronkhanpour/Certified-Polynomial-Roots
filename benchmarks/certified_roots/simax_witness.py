"""Reproduce timed outputs and compute outward *lower* bounds at fixed radii."""
import argparse
from pathlib import Path
from flint import arb, acb_poly, ctx
import numpy as np
from .simax_study import call, cases, worker
from .proposed_study import reader, write
from .proposed_audit import reconstruct
from verify_roots import _interleave


def witness(c, a, graded):
    n = len(c) - 1
    with ctx.workprec(512):
        z = _interleave(sorted(a.dyadic_roots(), key=lambda x: float(x.arg())))
        f = acb_poly(list(map(complex, c)))
        delta = acb_poly.from_roots(z) * f[n] - f
        r = arb(2) ** (-arb(40) / n) if graded else arb(1)
        lo = []
        hi = []
        for i in range(n + 1):
            w = r**i
            lo.append((delta[i].abs_lower() * w).lower())
            hi.append((f[i].abs_upper() * w).upper())
        # Round the reported endpoints outward once more at float conversion.
        return tuple(
            max(0.0, float(np.nextafter(float(x.lower()), -np.inf)))
            for x in (max(lo) / max(hi), sum(lo) / sum(hi))
        )


def run(data, out):
    trials = reader(data)
    writer = None
    with worker() as p, out.open("w", newline="") as fp:
        for i, (family, seed, c) in enumerate(cases()):
            if family not in ("graded", "double-ring"):
                continue
            for name in ("proposed", "FPR", "numpy"):
                rows = [x for x in trials if int(x["case"]) == i and x["solver"] == name]
                if not rows:
                    continue
                _, a, d = call(c, name, p)
                matches = sum(x["output_sha256"] == d for x in rows)
                _, upper, _, sampled = reconstruct(c, a, True)
                lo, one = witness(c, a, family == "graded")
                if not lo <= upper or (name == "proposed" and one > a.uniform):
                    raise ArithmeticError("inconsistent bounds")
                writer = write(
                    fp,
                    writer,
                    dict(
                        case=i,
                        family=family,
                        solver=name,
                        degree=len(c) - 1,
                        output_sha256=d,
                        matches=matches,
                        E_upper=upper,
                        sampled_upper=sampled,
                        log2_radius_times_n=-40 if family == "graded" else 0,
                        E_lower=lo,
                        U_lower=max(lo, one),
                        bits=512,
                    ),
                )
                print(family, name, len(c) - 1, lo, one, flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--data", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()
    run(args.data, args.out)
