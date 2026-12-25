"""Exact scalar inequalities added to the ordinary Focus budget."""
from fractions import Fraction as Q

from .enclose_budget import U2
from .focus_budget import check as focus_budget


def check():
    focus_budget()
    ratios = {}

    def charge(name, cost, bound):
        if not 0 < cost < bound:
            raise ArithmeticError(name)
        ratios[name] = Q(cost, bound)

    eps = Q(1, 1 << 53)

    # On AVX-512 the largest table has 2^18 entries. A small angle
    # supplies the lane offset. There can be two such phases and a
    # normalized product before the rotation of the frequency vector.
    short = 18 * (4096 + 44) + 4096 + 256
    charge("offset phase", short, 100000)
    charge("small phase exponent", Q(44, 7) * 7 / 1024, Q(1, 8))
    split = 2 * short + 512
    charge("split phase", split, 200000)
    stages = 256
    units = stages * (16 * 2100 + 100) + 21 * 100000 + split + 2**19 + 2**18
    charge("compensated stages", units * U2, 15_000_000 * U2)
    charge("low parts", (8 * stages + 15_000_000 * eps) * eps, 2100 * eps)

    # Derivative Horner feeds the high parts of the compensated value.
    # Scale complex mass by the absolute sum of the Gaussian filter.
    charge("value high part", 2100 * eps + 15_000_000 * U2, 2200 * eps)
    # Factor for complex multiply-add rounding along the longest path.
    expansion = (1 + 16 * eps) ** 96
    deriv = Q(101, 100) * 13 * 96 * Q(107, 100) * ((1 + 2200 * eps) * expansion - 1)
    charge("derivative", deriv, Q(1, 2**28))
    charge("derivative guard", Q(2048, 65536) + Q(1, 16) + Q(1, 2), Q(70, 100))

    # Bounds on the stored point displacement.
    small = Q(1, 2**31) + Q(1, 2**49)
    charge("fine integer range", small * (1 + eps) * 2**68 + 1, 2**38)
    charge("smaller component", Q(7, 8) * 2**30 + 2, 2**30)
    charge("point lower norm", (Q(9, 10) + Q(2, 2**49)) ** 2 * (1 + eps) ** 2, Q(13, 16))
    one = Q(1, 2) + small * eps * 2**68
    charge("coordinate grid", one, Q(501, 1000))
    charge("relative movement squared", 2 * one**2, Q(9, 10) ** 2)
    n = 2**20
    charge("added product error", Q(2 * (n + 1) * 2**10, 2**68), Q(73, 10**13))
    return ratios


if __name__ == "__main__":
    for name, ratio in check().items():
        print(f"{name:28s} {float(ratio):.8f} of budget")
