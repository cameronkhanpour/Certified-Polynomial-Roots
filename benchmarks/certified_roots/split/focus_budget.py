"""Rational checks for the localized refinement bounds.

This checks the indicated inequalities. It does not execute the C kernels
or assume that an individual list of proposed roots is accurate.
"""
from fractions import Fraction as Q

from .enclose_budget import U2, partial, tail, upper


def check():
    def require(test, name):
        if not test:
            raise ArithmeticError(name)

    # Rational brackets from the exponential series and Machin's formula.
    from .enclose_budget import atan_interval

    a, b = atan_interval(Q(1, 5))
    c, d = atan_interval(Q(1, 239))
    p, P = Q(314159, 100000), Q(314160, 100000)
    require(p < 16 * a - 4 * d < 16 * b - 4 * c < P, "pi")
    L, H = Q(69314, 100000), Q(69315, 100000)
    require(upper(L) < 2 < partial(H, 64), "log two")

    report = {}
    # exp error, growth along the weight and FFT recurrences.
    require(21 * (4096 + 44) < 100000, "twiddle depth")
    require(131072 + 31 * 2048 + 465 * 192 + 5000 < 2**19, "weight growth")
    require(256 * (16 * 2100 + 100) + 22 * 100000 + 2**19 + 2**18 < 15_000_000, "arithmetic")
    require(8 * 256 + 15_000_000 * Q(1, 2**53) < 2100, "low limbs")
    require((32 * P**2 - 168) / 1024 < Q(1, 2) and Q(168, 1024) < Q(1, 2), "weight ratio")
    require(1764 / (32 * p**2) < 23 and 16 * P**2 / 16 < 10, "weight exponent")
    require(0 < 168 - 16 * P**2, "side weight below one")
    # At a tested trial, |u / exp(2*a*q) - 1| < .000551.
    qx = Q(129, 256)
    rtest = Q(551, 10**6)
    require(upper(qx / 8) < Q(107, 100), "anchor size")
    require(Q(107, 100 * 2**17) < Q(9, 10**6), "coordinate step")
    require(rtest + Q(107, 100 * 2**17) < Q(56, 100000), "binomial argument")
    # For l >= 1 successive factors of the complex binomial series
    # have norm <= 1. Its first factor has norm below 0.1.
    require(32 * P / 1024 < Q(1, 10), "binomial exponent")
    t = Q(56, 100000)
    require(t**9 / (10 * (1 - t)) < 100 * U2, "binomial tail")

    for side in (False, True):
        name = "side" if side else "central"
        den = 32 if side else 16
        reach = 48 if side else 32
        rate = Q(2, den)
        ex = Q(14 if side else 7, 1000)
        lim = qx + ex
        r = rtest + Q(107, 100 * 4096)
        require(r / (1 - r) / rate < ex, "chart disk")
        require(lim < Q(52, 100), "horizontal range")
        require(upper(lim * rate) < (Q(104, 100) if side else Q(107, 100)), "coordinate conversion")
        require(upper(lim * rate) * 2 * P / rate * Q(1001, 1000) < (108 if side else 56), "motion")
        slope = Q(9, 2) if side else 6
        require(slope * L >= reach * rate, "slope")
        require(L * Q(199, 1000) - (slope * H - reach * rate) * qx > reach * rate * ex, "scale")
        # Bound sum exp(-l^2 / den + rate * |l| * lim) on all integers.
        # Each summand uses exp(x)>=its Taylor polynomial at positive x.
        end = reach + 1
        v = Q(52, 100)
        f = lambda k: Q(k, den) * (k - 2 * v)
        rat = 1 / partial(f(end + 1) - f(end), 64)
        omitted = 2 / partial(f(end), 160) / (1 - rat)
        full = 1 + 2 * upper(-f(1)) + sum(2 / partial(f(k), 64) for k in range(2, end)) + omitted
        require(full < 13, "Gaussian mass")
        # The 1% slack covers propagation of a small enlargement of the masses.
        ratio = (15_000_000 * U2 * full * Q(101, 100) + omitted) * 2**75
        require(ratio < 1, "Gaussian tail and arithmetic")
        report[name + " weighted"] = ratio
        require((Q(101, 10) if side else Q(71, 10)) ** 2 > den * P, "Poisson constant")
        common = upper(v * v / den)
        if side:
            # R = 168 + 2*pi*Im X in the strip  [47.7,224.2].
            guard = Q(2283, 256) + ex
            require(168 - 2 * P * (Q(4891, 256) + ex) > Q(477, 10), "first side")
            require(2 * P * guard < Q(562, 10), "side exponent")
            require(Q(43, 1000) * H < Q(1, 32), "side damping")
            # At first omitted frequency, R/2 >=55.9. Aliases cost
            # at most exp(-55.9) and exp(-195). Each next alias costs
            # at most exp(-400) times its predecessor.
            require(32 * p**2 - 2 * P * (Q(4891, 256) + ex) > 195, "side negative alias")
            require(32 * p**2 - 121 > 180, "decay")
            tiny = 1 / partial(195, 200)
            dom = 1 / partial(Q(559, 10), 160)
            cost = Q(101, 10) * (
                (dom + tiny) / (1 - tiny) + dom + 2**22 / partial(Q(1118, 10), 200)
            )
            ratio = common * cost * 2**75
            require(ratio < 1, "side aliases and vertical truncation")
            report["side omitted"] = ratio
            require(4 * 32 * p * p - 121 > 400, "next side echoes")
            require(((71 + Q(101, 2)) ** 2 + 16) * dom < Q(1, 10**19), "side curvature decay")
            t = reach + lim + Q(4891, 256) + ex + 16 * P
            require(
                common * Q(101, 10) * Q(104, 100) ** 2 * (t**2 + t + 17) / 2 < 2**17,
                "side curvature",
            )
        else:
            require(2 * 16 * p * p - 2 * P * (Q(1960, 256) + ex) > 200, "next central echoes")
            # For v in the indicated range the greatest alias is
            # attained at the edge of the frequency interval.
            require(Q(1960, 256) + ex < 16 * p, "central monotonicity")
            require(Q(3, 2) * P < 7 * L, "alias shift")
            require(Q(1960, 256) + ex < 4 * p, "curvature monotonicity")
            cost = (
                Q(71, 10)
                * 2
                / partial(8 * p * p - Q(3, 2) * P * ex, 170)
                / (1 - 1 / partial(200, 160))
            )
            ratio = common * cost / 8 * 2**112
            require(ratio < 1, "central aliases")
            report["central echoes"] = ratio
            require(Q(24, 10) * L > P / 2 and Q(87, 1000) * H < Q(1, 16), "curvature exponent")
            # |L+X+i*r*omega| is bounded by the Euclidean length.
            require((reach + lim) ** 2 + (Q(1960, 256) + ex + 4 * P) ** 2 < 39**2, "derivative")
            require(
                common * Q(71, 10) * Q(107, 100) ** 2 * (39**2 + 39 + 8) * upper(ex * P / 2) / 2
                < 2**14,
                "central curvature",
            )

    # Direct endpoints. The normalized row has at most 2^22 total mass.
    rad = Q(806, 1000)
    require((rad - Q(1, 4096)) ** 2 > Q(649, 1000) + Q(1, 2**45), "direct disk")
    require(2**22 * rad**512 + 512 * 128 * U2 < Q(1, 2**75), "direct value")
    require(
        (1 + 2**22 * (rad + Q(15, 100)) ** 512) / (1 - 7 * Q(1, 2**15)) < 64 * Q(15, 100) ** 2,
        "direct curvature",
    )
    return report


if __name__ == "__main__":
    for name, value in check().items():
        print(f"{name:20s}  {float(value):.6f} of allocated half-budget")
