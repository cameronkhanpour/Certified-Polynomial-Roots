"""Relative perturbations of polynomial roots.

Forms the *exact* finite-grid dyadics in Arb and isolates with python-flint.
This measures conditioning and backward errors. It is not an implementation
or timing test of Imbach–Moroz isolation.
"""
import argparse
import csv
import math
import random
from pathlib import Path

from flint import acb, acb_poly, arb, ctx

from verify_roots import backward_errors


def support(a, hull_only):
    indices = [i for i, x in enumerate(a[:-1]) if x != 0]
    if not hull_only:
        return indices
    h = []
    for i in indices:
        x = complex(a[i])
        y = math.frexp(max(abs(x.real), abs(x.imag)))[1] - 1
        while len(h) >= 2:
            (j, u), (k, v) = h[-2:]
            if (v-u)*(i-k) > (y-v)*(k-j):
                break
            h.pop()
        h.append((i, y))
    return [i for i, _ in h]


def _greedy(hull, y, slack):
    """Select intervals covering the whole slope line, advancing right."""
    if not hull:
        raise ValueError("expected at least one nonleading term")
    chosen = [hull[0]]
    i = 0
    while i+1 < len(hull):
        # The right endpoint for i minimizes (y_i + slack - y_j)/(j-i).
        # These chord slopes are unimodal along the concave hull.
        j = i+1
        u, v = y[hull[i]]+slack-y[hull[j]], hull[j]-hull[i]
        while j+1 < len(hull):
            num, den = y[hull[i]]+slack-y[hull[j+1]], hull[j+1]-hull[i]
            if num*v > u*den:
                break
            j += 1
            u, v = num, den
        # Rightmost term covering that endpoint. All terms between
        # the maximizing vertex j and the last eligible one qualify.
        while j+1 < len(hull) and (y[hull[j+1]]-y[hull[i]])*v + (hull[j+1]-hull[i])*u >= 0:
            j += 1
        chosen.append(hull[j])
        i = j
    return chosen


def _height8(x):
    """Floor of log2(|x|^8), exactly for finite binary64 components."""
    a, b = float(x.real).as_integer_ratio()
    c, d = float(x.imag).as_integer_ratio()
    return (((a*d)**2+(b*c)**2)**4).bit_length()-1-8*((b*d).bit_length()-1)


def _prune(chosen, y, rise):
    """Keep every interior vertex at least rise above its neighbor chord."""
    stack = []
    for k in chosen:
        while len(stack) >= 2:
            i, j = stack[-2:]
            if (y[j]-rise-y[i])*(k-i) >= (y[k]-y[i])*(j-i):
                break
            stack.pop()
        stack.append(k)
    return stack


SEPARATION = {"grouped": 96, "three": 12, "two": 400}


def grouped_support(a, mode="grouped"):
    """Either four, three or two groups of nonleading hull vertices."""
    from chart_cover import _hull, heights
    if mode in ("two", "three"):
        y = [_height8(x) if x else None for x in a[:-1]]
        if mode == "two":
            chosen = _prune(_greedy(_hull(y), y, 30), y, 10)
            count = 2
        else:
            chosen = _greedy(_hull(y), y, 20)
            count = 3
    elif mode == "grouped":
        y = heights(a[:-1])
        chosen = _greedy(_hull(y), y, 4)
        count = 4
    else:
        raise ValueError("expected 'grouped', 'three' or 'two'")
    return [chosen[k::count] for k in range(min(count, len(chosen)))]


def grid_plan(a, mode):
    """Return groups that share one real multiplier and the grid bit count."""
    n = len(a)-1
    if mode in SEPARATION:
        groups = grouped_support(a, mode)
        critical = 2*n-1
    elif mode in ("all", "hull"):
        groups = [[j] for j in support(a, mode == "hull")]
        critical = n+1
    else:
        raise ValueError("expected 'all', 'hull', 'grouped', 'three' or 'two'")
    return groups, (8*len(groups)*critical-1).bit_length()


def trial(a, seed, b, mode):
    n = len(a) - 1
    s = sum(x != 0 for x in a[:-1])
    groups, grid_bits = grid_plan(a, mode)
    t = len(groups)
    grid = 1 << grid_bits
    rng = random.Random(seed)
    with ctx.workprec(max(256, 2*b + 128 + 2*grid_bits)):
        eta = arb(2)**(-b)
        coeff = [acb(complex(x)) for x in a]
        for group in groups:
            xi = eta * (2*rng.randrange(grid) - grid) / grid
            for k in group:
                coeff[k] *= (1 + xi)
                assert coeff[k].is_exact()
        q = acb_poly(coeff)
        roots = q.roots(tol=2.0**(-b-64), maxprec=4*ctx.prec)
        if len(roots) != n:
            raise ArithmeticError("incomplete isolation")
        derivative = q.derivative()
        majorant = acb_poly([acb(abs(x)) for x in coeff])
        if mode in SEPARATION:
            bound = 64*SEPARATION[mode]*(1+eta)*s*t*(2*n-1)/eta
        else:
            bound = 64*(1+eta)*s*t*(n+1)*(1 if s == t else 3)/eta
        kmax = 0.0
        rounded = []
        for z in roots:
            kappa = abs(majorant(abs(z))) / abs(z * derivative(z))
            if not kappa.is_finite():
                raise ArithmeticError("inconclusive derivative enclosure")
            kmax = max(kmax, math.nextafter(float(kappa.upper()), math.inf))
            rounded.append(complex(z.mid()))
        nb, eb, _, _ = backward_errors(a, rounded)
        return kmax, float(bound), nb, eb


def binomial(n):
    return [(-1)**k * math.comb(n, k) for k in range(n+1)]


def families():
    yield "repeated", binomial(32)
    yield "double-ring", [1 if k in (0, 64) else -2 if k == 32 else 0 for k in range(65)]
    yield "hybrid", binomial(8) + [0]*55 + [-x for x in binomial(8)]
    # Every coefficient is a unit sign and z=1 is a multiple root.
    yield "thue-morse", [(-1)**i.bit_count() for i in range(64)]
    yield "graded", [c * 2.0**(6*k-96) for k, c in enumerate(binomial(32))]
    yield "complex", [c * (1j)**k for k, c in enumerate(binomial(24))]
    # A tall hull with many competing terms and an exact multiple root.
    for name, unit in [("staircase", -1), ("complex-staircase", 1j)]:
        yield name, [unit**j * c * 2.**(-20*(j-6)**2)
                     for j in range(13) for c in binomial(8)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trials", type=int, default=16)
    parser.add_argument("--modes", default="all,hull,grouped")
    parser.add_argument("--bits", type=int, default=52, help="eta is 2^(-bits)")
    parser.add_argument("--output", type=Path, default=Path("build/perturbation.csv"))
    args = parser.parse_args()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("w", encoding="utf8", newline="") as fd:
        writer = csv.writer(fd, lineterminator="\n")
        writer.writerow(("family", "n", "support", "perturbed", "random_bits", "seed", "bits", "kappa_upper", "K",
                         "rounded_normwise", "rounded_envelope", "outcome"))
        for family, a, mode in ((f, x, m) for f, x in families() for m in args.modes.split(",")):
            groups, width = grid_plan(a, mode)
            good = 0
            for seed in range(args.trials):
                try:
                    result = trial(a, seed, args.bits, mode)
                    outcome = "within-bound" if result[0] <= result[1] else "above-bound"
                    good += outcome == "within-bound"
                except (ArithmeticError, ValueError) as exc:
                    result = (None,) * 4
                    outcome = str(exc)
                writer.writerow((family, len(a)-1, mode, sum(map(len, groups)), len(groups)*width,
                                 seed, args.bits, *result, outcome))
            print(f"{family} {mode}: {good}/{args.trials} isolated and within the bound")


if __name__ == "__main__":
    main()
