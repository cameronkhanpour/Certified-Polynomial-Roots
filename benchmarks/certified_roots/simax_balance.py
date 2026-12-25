"""Separate endpoint-balancing sensitivity experiment on the graded inputs."""
from __future__ import annotations

import argparse
from hashlib import sha256
from math import log2
from pathlib import Path
from statistics import median
from time import perf_counter_ns

import numpy as np
from flint import acb

from .proposed_audit import reconstruct
from .proposed_study import TARGET, write
from .simax_study import cases, call, worker


def run(out):
    writer = None
    with worker() as p, out.open("w", newline="") as dest:
        for i, (family, seed, a) in enumerate(cases()):
            if family != "graded":
                continue
            n = len(a) - 1
            key = sha256(a).hexdigest()
            times = {"proposed": [], "FPR": [], "balanced": []}
            checks = {}
            for rep in range(-1, 6):
                names = list(times)
                start = (rep + i) % len(times)
                for slot, name in enumerate(names[start:] + names[:start]):
                    scale_ns = 0
                    if name == "balanced":
                        tic = perf_counter_ns()
                        tau = (log2(abs(a[0])) - log2(abs(a[-1]))) / n
                        s = np.exp2(tau)
                        b = a * np.exp2(tau * np.arange(n + 1))
                        scale_ns = perf_counter_ns() - tic
                        ns, r, _ = call(b, "FPR", p)
                        tic = perf_counter_ns()
                        r.roots = r.roots * s
                        scale_ns += perf_counter_ns() - tic
                        r.dyadic_roots = lambda z=r.roots: [acb(complex(w)) for w in z]
                        digest = sha256(r.roots).hexdigest()
                    else:
                        tau = 0
                        ns, r, digest = call(a, name, p)
                    if sha256(a).hexdigest() != key or len(r.roots) != n:
                        raise ArithmeticError("unexpected input change or output length")
                    if rep < 0:
                        continue
                    if digest not in checks:
                        checks[digest] = reconstruct(a, r, True)
                    norm, tropical, bits, sampled = checks[digest]
                    elapsed = (ns + scale_ns) * 1e-6
                    times[name].append(elapsed)
                    writer = write(
                        dest,
                        writer,
                        dict(
                            case=i,
                            degree=n,
                            seed=seed,
                            solver=name,
                            rep=rep,
                            slot=slot,
                            input_sha256=key,
                            output_sha256=digest,
                            log2_radius=tau,
                            scale_ms=scale_ns * 1e-6,
                            ms=elapsed,
                            N=norm,
                            E=tropical,
                            sampled=sampled,
                            bits=bits,
                            met=int(max(norm, tropical) <= TARGET),
                        ),
                    )
            print(n, *(f"{k} {median(t):.4g}" for k, t in times.items()), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    args.out.parent.mkdir(exist_ok=True, parents=True)
    run(args.out)
