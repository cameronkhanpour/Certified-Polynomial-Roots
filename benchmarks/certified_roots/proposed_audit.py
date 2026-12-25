"""Independent whole-product checks for the published complete-solver runs."""
from __future__ import annotations

import argparse
from hashlib import sha256
from pathlib import Path

from flint import acb_poly, arb, ctx
import numpy as np

from verify_roots import _envelope_bounds, _hull, _interleave, _upper
from .proposed_study import ARCHIVE, REPEATS, TARGET, _digest, call, reader, rows, write


def _scale_check(delta, base):
    """Upper bound every sorted partial sum ratio at seven test radii."""
    n = len(base) - 1
    worst = arb(0)
    for u, v in [(1, 4), (1, 2), (n, n + 1), (1, 1), (n + 1, n), (2, 1), (4, 1)]:
        r, weight = arb(u) / v, arb(1)
        errors, inputs = [], []
        for x, y in zip(delta, base, strict=True):
            errors.append((x * weight).upper())
            inputs.append((y * weight).lower())
            weight *= r
        errors.sort(reverse=True)
        inputs.sort(reverse=True)
        e, b = arb(0), arb(0)
        for x, y in zip(errors, inputs, strict=True):
            e += x
            b += y
            if not b > 0:
                return float("inf")
            worst = worst.max((e / b).upper())
    return _upper(worst, tight=True)


def reconstruct(a, result, scales):
    """Repeat at higher precision on inconclusive interval or close bound."""
    off = int(np.argmax(a != 0))
    values = list(map(complex, a[off:]))
    hull = _hull(values)
    with ctx.workprec(384):
        points = result.dyadic_roots()
        if len(points) != len(a) - 1 or not all(z.is_exact() and z.is_finite() for z in points):
            raise ArithmeticError("invalid dyadic root list")
        if off:
            for _ in range(off):
                points.remove(0)
        points = _interleave(
            sorted(points, key=lambda z: float(z.arg()) if not z.is_zero() else 0.0)
        )
    for bits in (384, 768, 1536, 3072, 6144, 12288):
        with ctx.workprec(bits):
            p = acb_poly(values)
            diff = acb_poly.from_roots(points) * p[len(points)] - p
            delta, base = [], []
            maximum, num, den = arb(0), arb(0), arb(0)
            for i, env in enumerate(_envelope_bounds(p, hull)):
                if not diff[i].is_finite() or not env > 0:
                    break
                x, y = diff[i].abs_upper(), p[i].abs_lower()
                maximum = maximum.max((x / env).upper())
                num += x * x
                den += y * y
                if scales:
                    delta.append(x)
                    base.append(y)
            else:
                n = _upper((num.upper() / den.lower()).sqrt(), tight=True)
                e = _upper(maximum, tight=True)
                if n <= result.normwise and e <= result.envelope:
                    s = _scale_check(delta, base) if scales else None
                    if s is None or s <= result.uniform:
                        return n, e, bits, s
    raise ArithmeticError(("product could not confirm bounds", len(a) - 1, result.detail))


def _archive():
    cached = {}
    for fname in ("split_packed_paired_audit.csv", "split_readout_stress_audit.csv"):
        for t in reader(ARCHIVE / fname):
            key = t["input_sha256"], t["output_sha256"], t.get("storage", "two-limb")
            if int(t["bits"]) >= 384:
                cached[key] = float(t["N"]), float(t["E"]), int(t["bits"]), fname
    return cached


def audit(out, panel, part, count, *, reuse=True):
    cached = _archive() if reuse else {}
    timing = reader(out / f"proposed_{panel}.csv")
    writer = None
    with (out / f"proposed_{panel}_audit_{part}.csv").open("w", newline="") as f:
        for i, (family, _, a) in enumerate(rows(panel)):
            if i % count != part:
                continue
            c = np.ascontiguousarray(a)
            h = sha256(c).hexdigest()
            group = [r for r in timing if int(r["case"]) == i]
            done = set()
            # Start with the stronger contract if the two answers coincide.
            for x in sorted(group, key=lambda x: x["solver"], reverse=True):
                key = x["input_sha256"], x["output_sha256"], x["storage"]
                if h != key[0]:
                    raise ArithmeticError("input changed")
                if key in done:
                    continue
                done.add(key)
                scales = x["solver"] == "proposed" and panel in ("primary", "small", "fresh")
                if not scales and key in cached:
                    n, e, bits, via = cached[key]
                    s = None
                else:
                    q = call(c, int(x["workers"]), x["solver"], {})
                    if _digest(q) != (key[2], key[1]):
                        raise ArithmeticError("list differs from timed output")
                    n, e, bits, s = reconstruct(c, q, scales)
                    via = "arb"
                for row in group:
                    if key[1:] == (row["output_sha256"], row["storage"]):
                        if not (
                            0 <= n <= float(row["N_bound"]) <= TARGET
                            and 0 <= e <= float(row["E_bound"]) <= TARGET
                        ):
                            raise ArithmeticError((i, family, n, e, row["detail"]))
                        if (
                            s is not None
                            and row["solver"] == "proposed"
                            and s > float(row["U_bound"])
                        ):
                            raise ArithmeticError("sampled scale bound")
                record = dict(
                    panel=panel,
                    case=i,
                    family=family,
                    degree=len(c) - 1,
                    input_sha256=h,
                    output_sha256=key[1],
                    storage=key[2],
                    via=via,
                    bits=bits,
                    N=n,
                    E=e,
                    sampled_U=s,
                    comparisons=7 * len(c) if scales else 0,
                )
                writer = write(f, writer, record)
            print(panel, i, family, len(c) - 1, len(done), flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--part", type=int, default=0)
    p.add_argument("--count", type=int, default=1)
    p.add_argument("--no-cache", action="store_true", help="recompute every product locally")
    p.add_argument("panels", nargs="+", choices=list(REPEATS))
    args = p.parse_args()
    if not 0 <= args.part < args.count:
        p.error("part must index an audit partition")
    for panel in args.panels:
        audit(args.out, panel, args.part, args.count, reuse=not args.no_cache)


if __name__ == "__main__":
    main()
