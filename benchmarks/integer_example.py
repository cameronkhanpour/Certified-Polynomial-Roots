"""Run step 6 directly on X^n - 1, bypassing all optional searches."""
from flint import acb_poly, ctx

from dyadic_depth import _parameters
from dyadic_restart import solve_integer


def recover(a):
    return solve_integer(a, bits=34, disks=False, cover=False,
                         native_cells="words-python", bitwise=True)


def example(n):
    a = [-1] + [0] * (n - 1) + [1]
    answer = recover(a)
    if answer.method != "integer" or len(answer.roots) != n or answer.bound != 2.0**-34:
        raise ArithmeticError("expected integer recovery at the requested precision")
    # For this input M(R) = max(1, R^n). Every R^j with j <= n is at
    # most M(R), so the unscaled coefficient 1-norm bounds U.
    with ctx.workprec(384):
        product = acb_poly([1])
        for root in answer.roots:
            product *= acb_poly([-root, 1])
        error = sum(abs(x) for x in (product - acb_poly(a)).coeffs())
        if not error < 7.28e-12 < answer.bound:
            raise ArithmeticError("independent product check inconclusive")
        upper = str(error.upper())
    bits, _ = _parameters(answer.stats.budget)
    print(f"n={n}  p={bits}  cells={answer.stats.cells}  "
          f"points={len(answer.roots)}  error={upper}", flush=True)


if __name__ == "__main__":
    for degree in (4, 8, 16):
        example(degree)
