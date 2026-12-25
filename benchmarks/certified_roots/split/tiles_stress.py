import numpy as np
from recovery import polynomial


def cases():
    for degree in (4096, 4097, 7001, 16384, 65536):
        for kind in ("real", "complex", "littlewood", "chirp"):
            for seed in range(902, 903 if kind == "chirp" else 908):
                yield kind, seed, polynomial(kind, degree, seed)
    names = (
        "ones",
        "unity",
        "integer-2",
        "pair",
        "off",
        "integer-square",
        "gaussian-7",
        "complex-cluster",
        "dense-5",
        "near-square",
        "split-square",
        "double-ring",
        "mignotte",
        "near-ring",
        "orders-8",
        "phases-8",
        "offsets-8",
        "damaged-16",
        "wild",
        "parabolic",
        "dynamic",
        "flat-spectrum",
    )
    for kind in names:
        for seed in range(
            11,
            12
            if kind in {"ones", "unity", "mignotte", "double-ring", "near-ring", "flat-spectrum"}
            else 15,
        ):
            yield kind, seed, polynomial(kind, 4096, seed)
    for exponent in (-1000, -550, 480, 1000):
        for kind in ("real", "complex"):
            a = polynomial(kind, 4096, 803)
            yield kind + "-scaled", exponent, np.ldexp(a.view(float), exponent).view(a.dtype)
    for n in (4099, 8192, 16384, 16385):
        for name in ("real", "complex"):
            c = polynomial(name, n, 9721)
            c[0] *= 2**-18
            c[-1] *= 2**-20
            yield name + "-small-ends", 9721, c
