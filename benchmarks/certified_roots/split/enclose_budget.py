"""Rational checks of the disk enclosure error bounds.

These verify inequalities in the analysis. They do not emulate floating-point
execution or validate any particular set of roots.
"""
from fractions import Fraction as Q
from math import factorial

U2 = Q(1, 2**106)


def tail(x, k):
    """Majorize the tail of exp(x) starting at degree k."""
    if not 0 <= x < k + 1:
        raise ValueError("tail needs a nonnegative argument below k+1")
    return x**k / factorial(k) / (1 - x / (k + 1))


def partial(x, k):
    p = Q(1)
    for j in range(k - 1, 0, -1):
        p = 1 + p * x / j
    return p


def upper(x):
    return partial(x, 64) + tail(x, 64)


def atan_interval(z):
    # Alternating series at z in (0,1).
    lo = sum((-1) ** j * z ** (2 * j + 1) / (2 * j + 1) for j in range(48))
    return lo, lo + z**97 / 97


def check():
    def require(condition, name):
        if not condition:
            raise ArithmeticError(name)

    a, b = atan_interval(Q(1, 5))
    c, d = atan_interval(Q(1, 239))
    pi_pair = Q(float.fromhex("0x1.921fb54442d18p+1")) + Q(float.fromhex("0x1.1a62633145c07p-53"))
    require(pi_pair - U2 < 16 * a - 4 * d < 16 * b - 4 * c < pi_pair + U2, "pi")
    require(tail(Q(1, 8), 21) < U2, "small exponential")
    for m, h in [(1024, 10), (4096, 8), (65536, 6)]:
        require(tail(Q(6801, 1000 * m), h + 1) < 24 * U2, "middle position")
    require(256 * (16 * 2100 + 100) + 18 * 100000 < 11000000, "operation charge")
    require(8 * 256 + 15000000 * Q(1, 2**53) < 2100, "low limbs")
    result = {}
    for edge, num, bits in [(121, 1101, 66), (183, 1354, 63), (289, 1701, 59)]:
        x = Q(num, 1000)
        require((x - Q(1, 4096)) ** 2 > Q(edge, 100) + Q(1, 2**45), "middle disk")
        mass = (2 + x + 1 / x) * upper(8 * x)
        cost = (15000000 + 10000) * U2 * mass * (1 + Q(1, 2**30)) + tail(8 * x, 80)
        ratio = cost * 2 ** (bits + 1)
        require(ratio < 1, "middle Taylor budget")
        result[f"middle {num}"] = ratio
    for edge, k in [(760, 32768), (1130, 524288), (1501, 8388608)]:
        require(32 * upper(8 * (Q(edge, 1000) + Q(1, 2**14))) < k, "middle remainder")
    x = Q(661, 1000)
    require((x - Q(1, 4096)) ** 2 > Q(435, 1000) + Q(1, 2**45), "side disk")
    require(Q(28, 100) - Q(1, 2**45) - 2 / (1 - x) ** 2 / 4096 > Q(275, 1000), "side decay")
    weighted = sum(
        (15000000 * (1 + Q(1, 2**30)) + 6000000 + 7000 * j**4) * x**j for j in range(144)
    )
    cost = U2 * weighted + x**144 / (1 - x) + 2**22 / partial(247 * Q(275, 1000), 200)
    require(cost * 2**74 < 1, "side Taylor budget")
    result["side"] = cost * 2**74
    require((Q(86, 100) - Q(1, 5)) ** 2 > Q(435, 1000) + Q(1, 2**45), "large side disk")
    require(Q(14, 186) > Q(75, 1000), "large disk decay")
    require(2**22 / partial(247 * Q(75, 1000), 80) < Q(4, 100), "side truncation")
    require(Q(104, 100) * 25 / (1 - 5 * Q(1, 2**15)) < 64, "side remainder")
    return result


if __name__ == "__main__":
    for name, ratio in check().items():
        print(f"{name:12s}  {float(ratio):.6f} of the allocated half-budget")
