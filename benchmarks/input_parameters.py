"""Recover precision parameters from archived inputs without solving a polynomial.

Run from the repository root with the benchmark dependencies installed.
Every regenerated input must match its archived bytes before it is included.
"""
import csv
from hashlib import sha256
from math import frexp
import sys

import numpy as np

from certified_roots import applications_study, orbit_study, overlap_study
from certified_roots import proposed_study, simax_study

DATA = proposed_study.ARCHIVE


def records(name):
    with (DATA / (name + ".csv")).open(newline="") as file:
        yield from csv.DictReader(file)


def panels():
    for panel in ("small", "primary", "fresh", "stress", "dense"):
        for i, (family, _, c) in enumerate(proposed_study.rows(panel)):
            yield panel, "proposed_" + panel, i, family, c
    for i, (family, _, c) in enumerate(simax_study.cases()):
        yield "external", "simax_comparison", i, family, c
    seen = set()
    for row in records("applications_study"):
        i = int(row["case"])
        if i in seen:
            continue
        seen.add(i)
        family, n = row["family"], int(row["degree"])
        generate = applications_study.GENERATORS[family][0]
        yield "apps" if n <= 16384 else "large", "applications_study", i, family, generate(n, int(row["seed"]))
    for i, (family, _, c) in enumerate(orbit_study.cases()):
        yield "orbit", "orbit_times", i, family, c
    for i, (s, family) in enumerate(overlap_study.cases("overlap")):
        yield "overlap", "overlap_times", i, family, overlap_study.example(s, family)


def parameters(c):
    # Common dyadic scaling cancels from the three bit lengths.
    i = int(np.argmax(c != 0))
    n = len(c) - 1 - i
    if n < 1 or not c[-1] or not np.isfinite(c).all():
        raise ValueError("expected a positive active degree and finite input")
    def height(z):
        return frexp(max(abs(z.real), abs(z.imag)))[1]
    peak = np.abs(c.view(np.float64)).max()
    tau = frexp(peak)[1] - min(height(c[i]), height(c[-1])) + 3
    t = n.bit_length()
    b = 34
    return n, b, tau, t, b + tau + t + 16


def main():
    known = {}
    output = []
    for panel, source, i, family, a in panels():
        if source not in known:
            known[source] = {(int(r["case"]), r["family"], r["input_sha256"]) for r in records(source)}
        c = np.ascontiguousarray(a)
        digest = sha256(c).hexdigest()
        if (i, family, digest) not in known[source]:
            raise ValueError(f"Input mismatch for {panel} case {i} ({family})")
        output.append((panel, i, family, len(c)-1, *parameters(c), digest))
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("panel", "case", "family", "degree", "active", "b", "tau", "T", "L", "input_sha256"))
    writer.writerows(output)


if __name__ == "__main__":
    main()
