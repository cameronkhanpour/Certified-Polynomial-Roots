# Certified Polynomial Roots

Compute all complex roots of a polynomial from its coefficients and certify the backward error of the whole factorization. The proposed method counts roots with multiplicity and keeps the input leading coefficient fixed.

[Solver](benchmarks/certified_roots/proposed.py) · [Lean proofs by theorem](lean/CertifiedRoots/AllRoots/README.md#preprint-results) · [Benchmark data](benchmarks/results/certified_roots) · [Reproducing the experiments](benchmarks/README.md)

## Download

The Python and C solver runs without Lean. A full clone or GitHub ZIP includes the proof sources in `lean/`. Only the optional proof check needs Lean and Mathlib.

To download the solver, benchmarks, and tests without the proofs, use a partial clone with sparse checkout.

~~~sh
git clone --depth 1 --filter=blob:none --sparse https://github.com/cameronkhanpour/Certified-Polynomial-Roots.git
cd Certified-Polynomial-Roots
git sparse-checkout set src benchmarks tests
~~~

After a sparse checkout, `git sparse-checkout add lean` fetches the proofs if you need them.

## Example

Supply the coefficients in **ascending powers**. For example, the roots of $1-5X+4X^2$ are $1/4$ and $1$.

~~~python
from certified_roots import solve

result = solve([1.0, -5.0, 4.0], tolerance=1e-10)
points = result.dyadic_roots()
print(points)
print(result.normwise, result.envelope, result.uniform)
print(result.proof)
~~~

Keep the points returned by `dyadic_roots()`, including any extra limbs and scale exponents. Rounding them to ordinary complex numbers can invalidate the certificate. The input must have finite real or complex binary64 coefficients, a nonzero leading coefficient, and a tolerance strictly between zero and one. A nonzero constant returns an empty list.

If you need ordinary binary64 coordinates, check the converted list separately.

~~~python
from certified_roots import certified_binary64

rounded, new_bound = certified_binary64([1.0, -5.0, 4.0], result, tolerance=1e-10)
~~~

Use `new_bound` only for the returned array. The conversion raises `ArithmeticError` if a point overflows or the new check cannot certify the list. In that case the original points and bound remain available. This extra check runs only on request.

## Build

Run the commands from the repository root. The CPU build uses Python 3.10 or newer, GCC with OpenMP, GNU Make, and GMP development files. The build works from a source archive without Git. The benchmarks used Python 3.11.5, NumPy 1.24.3, and python-flint 0.9.0. The native libraries go into `build/`. Use a virtual environment and install the Python interface in editable mode so the helper modules remain next to the native sources.

On Linux, use a shell with GCC and GMP available.

~~~sh
python -m pip install -e ".[test]"
make CC=gcc solver uniform
python benchmarks/certified_roots/build.py
python -m certified_roots.split.build --paired --focus --cepstrum
python -m certified_roots.split.build --orbits
~~~

On Windows, use PowerShell with MinGW-w64 GCC, GNU Make, and GMP on the search path.

~~~powershell
python -m pip install -e ".[test]"
mingw32-make CC=gcc solver uniform
python benchmarks/certified_roots/build.py
python -m certified_roots.split.build --paired --focus --cepstrum
python -m certified_roots.split.build --orbits
~~~

Run the example and tests from the repository root so the solver can find the compiled libraries. An editable install also makes `python -m certified_roots.split.build` available without setting `PYTHONPATH`. The last build command supplies the optional orbit and arc routines. The orbit kernel uses 128-bit integers and arithmetic signed right shifts on a little-endian host.

~~~sh
python -m pytest -q tests/test_proposed.py tests/test_overlap.py tests/test_arcs.py tests/test_scalar.py
~~~

The [Linux workflow](.github/workflows/linux.yml) builds the solver with GCC and GMP and runs the C tests and a subset of the Python tests. It runs on pull requests that change the solver or build and can also be started manually.

## What the certificate means

Let $P(X)=\sum_{j=0}^n a_jX^j$ and let $Q(X)=a_n\prod_{i=1}^n(X-z_i)$ be the polynomial determined by the returned points. Write $\Delta$ for the coefficient vector of $Q-P$, $D_Rx=(x_jR^j)_j$, and $S_k(x)$ for the sum of the $k$ largest coordinate magnitudes. With $U$ equal to `result.uniform`, the certificate gives

$$
S_k(D_R\Delta)\le U S_k(D_Ra),\qquad R>0,\quad 1\le k\le n+1.
$$

The same bound applies to every symmetric norm after any positive rescaling of the variable. The `normwise` and `envelope` fields give bounds for the relative coefficient 2-norm error and the tropical backward error. A multiple root of $P$ can split into several roots of $Q$, so a small backward error alone gives no guarantee that each root is close to its original position.

## Algorithm and proof scope

On dense inputs, we use local Taylor polynomials to find candidates and share Fourier evaluations between the polynomial and its reversal. When disjoint inclusion disks establish a matching, their relative radii bound the coefficient error. Other branches check the product directly. If the fast searches cannot certify a complete list, deterministic integer recovery starts from the input coefficients.

For active degree $n$, integer recovery takes $O(nL)$ operations on $O(L)$-bit words, where $L$ is the sum of the target bit count, the coefficient height parameter, the degree bit length, and 16. The [input parameters](benchmarks/results/certified_roots/input_parameters.csv) give these values for the archived cases.

At fixed input format and tolerance, the worst-case schedule takes $\Theta(n\log n)$ operations on growing words of $O(\log n)$ bits and uses $O(n)$ live words. The indexed bit bound is $O(n\log^2 n)$ with fast integer multiplication. These are operation counts for the stated arithmetic model.

The [Lean development](lean/CertifiedRoots/AllRoots/README.md) proves the mathematical recovery result and bounds the work and storage of the reference construction. The optimized Python and C implementations have separate floating-point assumptions. They require round-to-nearest binary64 arithmetic, gradual underflow, the specified evaluation order, and valid outward enclosures. Avoid unsafe floating-point optimization flags. Equivalence between the compiled code and the Lean construction remains unverified.

## Reproduce and cite the results

The [benchmark guide](benchmarks/README.md) explains how to identify the search that returned each list, which tolerances the comparison solvers used, and how to run the integer recovery example. Use the [software citation](CITATION.cff) and include the Git commit of the source snapshot you used.

## Check the proofs (optional)

The [Lean workflow](.github/workflows/lean.yml) checks the proofs and runs the axiom audit on proof-related pull requests or by manual dispatch. To check locally, run these commands from `lean/` with the pinned toolchain and Mathlib version.

~~~sh
lake exe cache get
lake build CertifiedRoots
lake env lean Audit.lean
~~~
