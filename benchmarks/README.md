# Reproducing the experiments

Use the [build instructions](../README.md#build) first. Run the commands from the repository root. The [archived measurements](results/certified_roots) include input and output hashes so a replay can distinguish identical root lists from fresh samples. The archived experiments used a Ryzen 5 7600X3D running 64-bit Windows. Timings include retries and certification. Separate product audits run outside the timer.

| Experiment | Archived records |
|---|---|
| Proposed method and unpaired baseline | [356 matched cases and worker settings](results/certified_roots/proposed_summary.csv) |
| Extra cost of certification across all scales | [Paired refinement with two stopping rules](results/certified_roots/proposed_ablation.csv) |
| Single-worker comparison | [Package timings](results/certified_roots/simax_comparison.csv), [scaling](results/certified_roots/simax_balance.csv), [lower bounds](results/certified_roots/simax_witness.csv) |
| Applications and classical stress cases | [Original runs](results/certified_roots/applications_study.csv), [core replay](results/certified_roots/adjacent_core.csv), [adjacent-coefficient test](results/certified_roots/adjacent_study.csv) |
| Structured inputs | [Root orbits](results/certified_roots/orbit_times.csv), [expansion kernels](results/certified_roots/orbit_lifts.csv), [automatic expansion](results/certified_roots/orbit_auto.csv), [overlapping blocks](results/certified_roots/overlap_times.csv) |

In the matched timing files, `proposed` denotes the proposed method, `original` the unpaired baseline, and `paired` the paired solver with only the normwise and tropical tests. The [fixed seeds](certified_roots/seeds.py) reproduce the fresh-seed and application inputs. The two worker settings on the dense panel use the same coefficients.

In the original application records, read the numeric `sampled` field for the seven-scale diagnostic. Where that field is empty, the older `pass_U` flag may repeat the joint normwise and tropical result. The original study sampled 41 of the 47 core inputs. The separate replay sampled all 47. The original degree-65,536 FIR entries are time limits, so use the replay for completed solves.

## Matching the archived inputs

In a separate CPython 3.11 environment, run `python -m pip install -e ".[replay]"`. This pins NumPy, SciPy, and python-flint for input regeneration. The default solver installation leaves those versions flexible. Libraries, hardware, and math routines can still affect the last bits.

Run `python benchmarks/input_parameters.py > regenerated.csv` from the repository root. This regenerates coefficients without calling any solver or timer. It checks the bytes against the archived hashes before writing the [parameter rows](results/certified_roots/input_parameters.csv). A mismatch identifies the panel and case. Each row gives the original degree, the degree after removing zero roots, and the four recovery parameters. At tolerance 1e-10, `b` is 34. For each nonzero coefficient take the binary exponent of its larger absolute component. Subtract the smaller endpoint exponent from the largest exponent and add three to get `tau`. Then `T` is the active degree's bit length and `L = b + tau + T + 16`. These are input properties even when the solver never invokes integer recovery.

Run `python benchmarks/archive_statistics.py` to compute the performance profiles, relative interquartile ranges, and local growth exponents from the saved times. The profiles count an input as a success only if every repetition passed both coefficient tests.

## Interpreting the results

The `detail` field describes the accepted result. It can name a candidate search, a product check, or both. The files do not count calls to internal kernels or record every rejected attempt. Count distinct cases for the proposed method, since one input can have several repetitions.

* All 12 dense Gaussian inputs used `roots-paired` under both worker settings. The disk certificate applies to the returned two-limb coordinates.
* In the 30-case package comparison, `roots-paired` supplied the degree-4096 real Gaussian, complex Gaussian, and Littlewood results. The double ring at that degree used `roots-block`. The other 26 cases used the general searches.
* For the 47 application and stress cases through degree 16,384, all accepted results came from the general searches. The label `paired-lattice` on the degree-256 FIR input denotes a lattice product check. The synthetic Fisher family uses a modulated binary entropy profile. The Chebyshev generator truncates integer magnitudes to 53 bits before scaling.

The proposed method targets a coefficient backward error of `1e-10`. The adapters request 53-bit root approximations from MPSolve and a 53-bit relative cluster target from pwpoly. They return binary64 coordinates and repeat cluster centers according to multiplicity. For the proposed method the audit retains any additional limbs or exponents. Timing ratios describe these particular settings. The independent coefficient tests apply to the representations supplied to the audit.

## Integer recovery

Run `python benchmarks/integer_example.py` to bypass the optional searches on $X^n-1$ for $n=4,8,16$. This example checks all three products with 384-bit Arb arithmetic and reports the precision and number of visited cells. It records no timings.

## Optional components

* [OpenCL grid evaluation](certified_roots/grid.cl) supplies proposal values through [the device interface](certified_roots/device.py). Only this optional backend needs PyOpenCL and an OpenCL runtime. Certificates are checked on the host.
* [The companion QR baseline](../src/amvw_baseline.c) and [multishift QR](../src/ms_amvw.c) implement companion-matrix routines. The native solver can call the multishift code on small blocks. The comparison labeled FPR runs the separate Julia package on the complete input.
* The [OpenMP build](certified_roots/build.py) selects the parallel sweep and product routines using `POLYROOTS_SWEEP` and `POLYROOTS_PRODUCT`. The [optional product builds](certified_roots/split/build_product.py) also select the ordering routines and either the tight or the interleaved check. All use the same checked-in sources.

## Matched comparisons

The PowerShell commands below keep new results in `build/`. The offline audit can reuse an archived product check when both hashes and the storage format match. Add `--no-cache` to the audit command to reconstruct all products again.

~~~powershell
$env:OPENBLAS_NUM_THREADS = '1'
$env:MKL_NUM_THREADS = '1'
$env:OMP_NUM_THREADS = '1'
$run = 'build/comparison'
python -m certified_roots.proposed_study --out $run small primary fresh stress dense
python -m certified_roots.proposed_ablation --out $run
python -m certified_roots.proposed_audit --out $run small primary fresh stress dense
python -m certified_roots.proposed_evidence --out $run
~~~

## Package comparisons and the application replay

The Julia worker uses the [Julia environment](julia/Project.toml). The archived versions were Julia 1.12.4, FastPolynomialRoots.jl 1.0.3, and PolynomialRoots.jl 1.1.0. Keep the thread settings above.

~~~powershell
$run = 'build/external'
julia --startup-file=no --project=benchmarks/julia -e 'using Pkg; Pkg.instantiate()'
python -m certified_roots.simax_study --out "$run/simax_comparison.csv"
python -m certified_roots.simax_witness --data "$run/simax_comparison.csv" --out "$run/simax_witness.csv"
python -m certified_roots.simax_balance --out "$run/simax_balance.csv"
~~~

The replay uses the saved inputs and runs the proposed method without the comparison packages.

~~~powershell
python -m certified_roots.adjacent_study --audit-core
python -m certified_roots.adjacent_study
~~~

The [five-solver driver](certified_roots/applications_study.py) also requires the Windows libraries for MPSolve and PWPoly. Build the [MPSolve adapter](mpsolve_adapter.c) and [PWPoly adapter](pwpoly_bridge.c) against their respective dependencies. The driver looks for `build/mpsolve/mps_bridge.dll` and `build/pwbridge.dll`. The repository omits third-party binaries. The default limit of 40 seconds per call matches the archive. After a timeout, the driver marks the remaining repetitions for that solver and input as timed out. Pass `--out build/applications.csv` to keep the original records intact. In [the standalone comparison](pwpoly_compare.py), `--accuracy 53` sets the cluster target for budget zero. The separate `--bits 52` option sets the perturbation radius for positive isolation budgets.

## Structured inputs

The orbit comparison includes the stride search. Each independent product check uses the actual returned points, including low limbs and exponents. The validation passes on the largest inputs can take several minutes.

~~~powershell
$run = 'build/structured'
python -m certified_roots.orbit_study --out $run
python -m certified_roots.orbit_study --out $run --lifts
python -m certified_roots.orbit_study --out $run --auto
python -m certified_roots.orbit_study --out $run --audit proposed
python -m certified_roots.orbit_study --out $run --audit orbits
python -m certified_roots.orbit_study --out $run --audit auto
python -m certified_roots.orbit_study --out $run --verify
python -m certified_roots.overlap_study --out $run
python -m certified_roots.overlap_study --out $run --audit
~~~
