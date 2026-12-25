"""Replay application inputs with the adjacent-coefficient certificate.

Run from the repository root with single-threaded BLAS. Timings include
the complete solve. No timeout or mocked fallback is used here.
The recorded 480 s FIR limit is retained in the original archive.
"""
from __future__ import annotations

import argparse
import csv
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from time import perf_counter_ns

from flint import nmod_poly

from . import proposed
from .applications_study import GENERATORS, LARGE_FAMILIES, ROOT
from .proposed_audit import reconstruct
from .proposed_study import TARGET, _digest, write

RESULTS = ROOT / "benchmarks" / "results" / "certified_roots"
FIR = "fir_spectral"


def square_free(c):
    """Sufficient witness for the exact dyadic input, independent of solving."""
    prime = 65537
    coeff = [m * pow(d, -1, prime) % prime for m, d in map(float.as_integer_ratio, c)]
    p = nmod_poly(coeff, prime)
    return p.degree() == len(c) - 1 and p.gcd(p.derivative()).degree() == 0


def envelope_obstruction(c):
    """Prove K > 276 for any transfer from E alone on the largest FIR row.

    The tent under the two log-envelope chords has exact rational heights.
    Its leading entry is zero. At radius one take all the coordinates.
    """
    m, d = 32768, 28500
    if len(c) != 2*m + 1:
        raise ValueError("Expected the degree-65536 FIR row")
    x = [Fraction(abs(float(v))) for v in c]
    q = Fraction(199881, 200000)
    edge = q**d
    if x[m]*edge > min(x[m-d], x[m+d]):
        raise ArithmeticError("Chord hypothesis failed")
    mass = x[m]*(1 + 2*q*(1-edge)/(1-q))
    return mass / sum(x)


def inputs():
    with (RESULTS / "applications_study.csv").open(newline="") as f:
        archive = {(r["family"], int(r["degree"])): r
                   for r in csv.DictReader(f) if r["solver"] == "proposed"}
    cases = [(FIR, n) for n in (*GENERATORS[FIR][1], 65536)]
    cases.extend((fam, 65536) for fam in LARGE_FAMILIES if fam != FIR)
    for family, n in cases:
        record = archive[family, n]
        c = GENERATORS[family][0](n, int(record["seed"]))
        if sha256(c).hexdigest() != record["input_sha256"]:
            raise ValueError(f"Input differs from the archive for {family} at {n}")
        yield record, c


def run(out):
    # Fail early on an old build before attempting the expensive FIR case.
    from dyadic_solver import _solver
    if "real" not in _solver().verifier._adjacent:
        raise RuntimeError("Rebuild the packed checker with make packed")
    writer = None
    audits = {}
    with out.open("w", newline="") as f:
        for record, c in inputs():
            family, n = record["family"], len(c) - 1
            simple = int(square_free(c)) if family == FIR else ""
            large = n == 65536
            if large and family == FIR:
                lower = envelope_obstruction(c)
                if lower <= 276:
                    raise ArithmeticError("Envelope obstruction failed")
                print(f"Envelope transfer needs K >= {float(lower):.6f}", flush=True)
            settings = [(True, 1), (True, 6)] if large else [(False, 1), (True, 1)]
            # Small FIR comparisons alternate schedules. At high degree
            # alternate requested team sizes and record actual dispatch.
            repeats = 3 if family == FIR else 1
            for rep in range(repeats):
                for adjacent, workers in settings[::(-1 if rep % 2 else 1)]:
                    info = {}
                    start = perf_counter_ns()
                    ans = proposed.solve(c.copy(), TARGET, workers=workers, info=info, adjacent=adjacent)
                    ms = (perf_counter_ns() - start) * 1e-6
                    if not 0 <= ans.uniform <= TARGET:
                        raise ArithmeticError("Missing all-scale guarantee")
                    storage, key = _digest(ans)
                    identity = (record["input_sha256"], storage, key)
                    if identity not in audits:
                        audits[identity] = reconstruct(c, ans, True)
                    ne, ee, bits, us = audits[identity]
                    if not (ne <= ans.normwise and ee <= ans.envelope and us <= ans.uniform):
                        raise ArithmeticError("Independent reconstruction failed")
                    writer = write(f, writer, dict(
                        family=family, degree=n, adjacent=int(adjacent), workers=workers, rep=rep,
                        route=info["route"], ms=round(ms, 4), detail=ans.detail, proof=ans.proof,
                        certified_U=ans.uniform, N=ne, E=ee, sampled=us, bits=bits,
                        square_free_65537=simple, input_sha256=record["input_sha256"],
                        storage=storage, output_sha256=key,
                    ))
                    print(f"{family} {n} {adjacent=} {workers=} {ms:.2f} ms {ans.proof}", flush=True)


def audit_core(out):
    """Repeat every core solve with the proposed method and sample every output including degree 16384."""
    with (RESULTS / "applications_study.csv").open(newline="") as f:
        records = [x for x in csv.DictReader(f) if x["solver"] == "proposed"
                   and int(x["degree"]) <= 16384 and int(x["rep"]) == 0]
    if len({x["case"] for x in records}) != 47:
        raise ValueError("Incomplete core panel")
    writer = None
    with out.open("w", newline="") as f:
        for old in records:
            n, family = int(old["degree"]), old["family"]
            c = GENERATORS[family][0](n, int(old["seed"]))
            if sha256(c).hexdigest() != old["input_sha256"]:
                raise ValueError(f"Input differs for {family} at {n}")
            ans = proposed.solve(c.copy(), TARGET, workers=1)
            storage, digest = _digest(ans)
            ne, ee, bits, us = reconstruct(c, ans, True)
            if not (max(ne, ee) <= TARGET and us <= ans.uniform <= TARGET):
                raise ArithmeticError(f"Audit failed for {family} at {n}")
            writer = write(f, writer, dict(
                case=old["case"], family=family, degree=n, proof=ans.proof, detail=ans.detail,
                N=ne, E=ee, sampled=us, certified_U=ans.uniform, bits=bits,
                matches_archive=int(digest == old["output_sha256"]),
                input_sha256=old["input_sha256"], storage=storage, output_sha256=digest,
            ))
    print(f"Checked {len(records)} distinct inputs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--audit-core", action="store_true")
    args = parser.parse_args()
    name = "adjacent_core.csv" if args.audit_core else "adjacent_study.csv"
    task = audit_core if args.audit_core else run
    task(args.out or ROOT / "build" / name)
