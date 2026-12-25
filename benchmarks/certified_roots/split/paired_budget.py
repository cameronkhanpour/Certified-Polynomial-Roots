"""Rational checks specific to the shared Fourier grid."""

from fractions import Fraction as Q

from .compact_budget import check as compact_budget
from .enclose_budget import U2, partial, upper


def check():
    # Includes the brackets for pi, log(2), the two-limb base charges and
    # all the ordinary center/side bounds.
    compact_budget()
    ratios = {}

    def charge(name, cost, bound):
        if not 0 < cost < bound:
            raise ArithmeticError(name)
        ratios[name] = Q(cost, bound)

    p, P = Q(314159, 100000), Q(314160, 100000)
    lo, hi = Q(69314, 100000), Q(69315, 100000)
    eps = Q(1, 2**53)
    u = Q(107, 100)
    step = Q(551, 10**6) + u / 4096
    h = Q(18, 1000)
    qx = Q(129, 256)
    x = Q(524, 1000)
    d = Q(5000, 256) + h
    charge("real part of chart", qx + h, x)
    charge("radial guard", 2 * P * h + Q(1, 1000), Q(1, 2))
    charge("largest table exponential", Q(4096 * 2, 34 * 256 * 8), Q(1, 8))
    charge("phase binomial exponent", 42 * P / 8192, Q(1, 10))
    charge("gain exponent", 2 + 4 * P**2 * Q(36, 100), 17)
    charge("compensated weight", 131072 + 31 * 2048 + 465 * 192 + 5000, 2**19)
    charge("synthesis per unit", Q(13, 2**79), Q(1, 2**75))

    # The ordinary derivative uses a tighter rounding allowance than in
    # compact_budget, with exactly the same recurrence extended to 104 multiply-adds.
    delta = Q(101, 100) * 13 * 104 * u * ((1 + 2200 * eps) * (1 + 16 * eps) ** 104 - 1)
    charge("fresh derivative", delta, Q(1, 2**30))

    # (denominator, lower/upper n/m, shift slope, damping rate, motion).
    for b, low, high, slope, damp, motion in [
        (34, Q(2, 5), Q(1, 2), Q(41, 10), Q(41, 1000), 124),
        (42, Q(1, 4), Q(2, 5), Q(36, 10), Q(33, 1000), 144),
    ]:
        label = f"D={b} "
        C, c = b * P**2, b * p**2
        reach = 52 if b == 42 else 48
        rate = Q(2, b)
        charge(label + "filter argument", Q(reach**2, b), 68)
        charge(label + "tilt", C * high, 168)
        charge(label + "input exponent", C * high**2 / 4, 21)
        charge(label + "weight ratio", C * (high + Q(1, 8192)) / 8192, Q(1, 32))
        charge(label + "radial reach", max(225 - c * low, C * high - 47), 2 * p * Q(195, 10))
        charge(label + "chart disk", step / (1 - step) / rate, h)
        charge(label + "inverse coordinate", upper(rate * x), Q(104, 100))
        charge(label + "motion", upper(rate * x) * b * P * Q(1001, 1000), motion)
        charge(label + "slope", reach * rate, slope * lo)
        charge(
            label + "shift", (slope * hi - reach * rate) * qx + reach * rate * h, Q(199, 1000) * lo
        )
        charge(label + "damping", (damp + Q(1, 100000)) * hi, Q(1, b))

        def exponent(j):
            return j * (j - 2 * x) / b

        # A geometric majorant starting at the first omitted term.
        end = reach + 1
        ratio = 1 / partial(exponent(end + 1) - exponent(end), 64)
        omitted = 2 / partial(exponent(end), 160) / (1 - ratio)
        full = (
            1 + 2 * upper(-exponent(1)) + sum(2 / partial(exponent(j), 64) for j in range(2, end))
        )
        full += omitted
        charge(label + "filter mass", full, 13)
        charge(
            label + "arithmetic and tail",
            full * Q(101, 100) * 15_000_000 * U2 + omitted,
            Q(1, 2**75),
        )

        # All coefficients are retained. First positive alias is maximal
        # at x=n/m, first negative alias at x=0.
        charge(label + "positive slope", 225, 2 * c)
        pos = (c - 225) * (1 - high)
        neg = c * (1 - high) + 47
        charge(label + "next echo", 400, (3 - high) * c - 225)
        echoes = (1 / partial(pos, 210) + 1 / partial(neg, 270)) / (1 - 1 / partial(400, 160))
        pref = Q(23, 2) if b == 42 else Q(104, 10)
        charge(label + "Poisson constant squared", b * P, pref**2)
        common = pref * upper(x * x / b)
        charge(label + "aliases", common * echoes, Q(1, 2**75))
        first = reach + x + d + b * P * high
        second = first**2 + first + Q(b, 2)
        charge(label + "curvature", common * Q(104, 100) ** 2 * second / 2, 2**17)

    return ratios


if __name__ == "__main__":
    for name, ratio in check().items():
        print(f"{name:35} {float(ratio):.9f} of budget")
