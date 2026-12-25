# Lean proofs for certified polynomial root finding

[CertifiedRoots.AllRoots](../AllRoots.lean) imports the proofs for the proposed
method. [Complete](Complete.lean) gives the result about the returned
root list, and [Accounting](Accounting.lean) relates the cost model to
the same computation.

## Preprint results

The numbers below follow *Computing all roots of a polynomial*. Each link
opens a Lean declaration. Names are relative to `CertifiedRoots.AllRoots`
unless they start with `FastStage2` or `DyadicRecovery`, which are relative
to `CertifiedRoots`. Section 5.8 describes the scope of the formalization.

| Preprint | Lean declarations | What the proof covers |
|---|---|---|
| Equations (1.1) and (1.2) | [`FastStage2.prodPoly`](../FastStage2.lean#L463), [`Stable.largest`](Largest.lean#L31), [`Stable.symmetric`](Symmetry.lean#L131) | The product with a specified leading coefficient, the largest weighted sums and the symmetric norm bound. |
| Proposition 3.1 | [`Tropical.affine`](Heights.lean#L94), [`Tropical.scale`](Normalization.lean#L37), [`Tropical.normalization`](Normalization.lean#L102) | The envelope, the supremum over positive scales and the comparison with free normalization. |
| Theorem 3.2 | [`disk_transfer`](Disks.lean#L53), [`relative_motion`](Disks.lean#L64) | The simultaneous bound for relative root displacements. The second result constructs displacements from inclusion bounds. |
| Lemma 3.3 | [`sparse_test`](Sparse.lean#L118) | The sparse coefficient inequality at every positive scale. Set `R = 1` for the displayed lemma. |
| Equation (3.1), Sections 3.5 and 3.6 | [`log_transfer`](LogPath.lean#L105), [`disk_guard`](Disks.lean#L96), [`Sharpness.independent`](Sharpness.lean#L101) | The exponential path, the squared scalar check and the lower bound for independent displacements. |
| Proposition 3.4 | [`density`](Density.lean#L55), [`Prefix.test`](Prefixes.lean#L95) | The two-scan mass bound and a sufficient test based on prefix and suffix estimates. |
| Proposition 3.5 | [`adjacent`](Certificates.lean#L35) | The adjacent-coefficient test in equation (3.2), including both endpoints. |
| Theorem 4.1 | [`recovery_correct`](Complete.lean#L160), [`recovery_precision`](Complete.lean#L174), [`bits_spec`](Complete.lean#L66) | Step 6 of Algorithm 1, including the dyadic target, the list length and the roots of the reconstructed polynomial. See the [Appendix A guide](#appendix-a-and-the-cost-of-recovery) for the cost model. |
| Corollary 4.2 | [`run_correct`](Complete.lean#L121), [`Capped.complete_resources`](WorstCase.lean#L237) | Correctness with certified optional attempts. Worst-case charges assume a fixed terminating policy and a fixed degree cutoff. |
| Proposition 4.3 | [`boundary_work`](Schedule.lean#L114) | Upper and lower bounds on the number of positive-order updates on the boundary ring when `n > 29 L`. |
| Theorem 6.1 | [`Orbit.additive`](Orbits.lean#L57), [`Orbit.emitted`](Orbits.lean#L40) | The factor and rounding estimates for additive orbits under the stated input, seed and grid assumptions. The general scalar operation count is a separate argument in the preprint. |
| Theorem 6.2 | [`Overlap.transfer`](Overlap.lean#L101) | The bound in equation (6.2) before rounding. Use the leading-coefficient ratio for `z`. |
| Corollary 6.3 | [`Orbit.overlap`](Orbits.lean#L73) | The rounding step given the pre-rounding bound and the displacement estimate. The preprint supplies the complexity argument for small factors. |
| Proposition B.1 | [`DyadicRecovery.Spread.significands`](../DyadicRecovery/Storage.lean#L101) | The lower bound for both coordinates of at least `n/32` distinct output points for $X^n-1$. |

### Appendix A and the cost of recovery

Sections A.1–A.4 cover the grid, translations and root counts described
[below](#how-the-recovery-proof-is-constructed). For the transfer to the
input coefficients in Theorem 4.1, [`DyadicRecovery.Rows.uniform`](../DyadicRecovery/Largest.lean#L87)
bounds the error at an arbitrary positive scale. [`of_control`](Estimates.lean#L48)
gives the simultaneous bound and [`restore`](Output.lean#L47) restores the exact
zeros at the origin.

The integer translations and Graeffe rows agree with the mathematical
traversal by
[`IntegerProduct.run_eq`](IntegerVisits.lean#L126) and [`IntegerProduct.rows_eq`](IntegerGraeffe.lean#L102).

For Section A.5, [`recovery_accounting`](Accounting.lean#L23) identifies the execution.
[`recovery_theta`](Accounting.lean#L56) and [`measured_theta`](Accounting.lean#L87) bound the
geometric and measured word charges. [`live_linear`](ResourceBounds.lean#L51) and
[`indexed_log_squared`](ResourceBounds.lean#L76) give the fixed-tolerance storage and
indexed bit bounds. The [limits of the result](#limits-of-the-result)
explain which operations the model charges.

### Auxiliary results

[TropicalStage1](../TropicalStage1.lean) treats tropical splitting and
companion matrices. [FastStage2](../FastStage2.lean) contains annular
estimates and interpolation bounds for Ehrlich–Aberth corrections.
These results have no separate theorem numbers in the preprint. The
stage names identify internal routines. Algorithm 1 has its own six steps.

## What is proved from the input alone

For a nonzero polynomial $P$ with finite complex binary64 coefficients
and $0<\varepsilon<1$, call `run hp row he hu []`. The empty list
disables optional attempts. The hypotheses are nonzero input,
`BinaryRow P` and the two inequalities on the tolerance.

* `recovery_correct` proves that every output coordinate is dyadic, the
  list has length $\deg P$, and $Q=P_{\deg P}\prod_{z\in L}(X-z)$
  has precisely that degree and that list of roots, with multiplicities.
  The root multiset assertion concerns $Q$. Multiple roots of $P$ may split.
* `recovery_precision` proves the three bounds in [Correct](Output.lean)
  at $2^{-b}$, where `bits_spec` proves that $b$ is the least natural
  number with $2^{-b}\le\varepsilon$. These are the all-scale
  threshold inequality, the Euclidean bound and the tropical bound.
  [`Stable.largest`](Largest.lean#L31) gives every top-$k$ comparison,
  including ties, and [`Stable.symmetric`](Symmetry.lean#L131) gives the
  symmetric gauge version.
* `run_correct` allows a finite list of optional attempts. The first
  success must carry a test from [Driver](Driver.lean). A refusal carries
  no evidence. Complete refusal uses the same recovery construction.
  The tolerance here is $\varepsilon$.

These are mathematical, noncomputable Lean definitions. In particular
the caller supplies no grid, trace, root matching, separation bound,
local model, initial guesses or success assumption for recovery.
The older `solve_correct`, `binary64` and `Search.sound` are still
available for reasoning from externally produced traces.

## How the recovery proof is constructed

1. [Complete](Complete.lean) represents each finite component by an
   integer significand and binary exponent, removes exact origin
   factors, handles monomials and proves the existence of a full-span
   plan with spread at most 2100. [Recovery](Recovery.lean) links the
   terminating grid search to the required capacity.
2. [Cutoff](Cutoff.lean) verifies the regular and boundary frequency
   cutoffs and the rounded Taylor tail loop in [Schedule](Schedule.lean).
   [Radial](Radial.lean) proves the radial update and folding identities.
   [Twiddles](Twiddles.lean) proves half-angle and binary power table
   errors. [Chirps](Chirps.lean), [Bluestein](Bluestein.lean) and
   [GroupFloors](GroupFloors.lean) treat the four unit factors, chirp
   convolution and four componentwise floors in each transform group.
   [Transform](Transform.lean) and [Angular](Angular.lean) propagate
   the errors to the final grid. [Models](Models.lean) proves
   the mass and uniform approximation estimates for the resulting rows.
   [Atlas](Atlas.lean) constructs a cover of the unit disk.
3. [GridSchedule](GridSchedule.lean) and [Visits](Visits.lean) compute
   the stored row at each square. [GridTree](GridTree.lean) builds the
   reachable tree, with the terminal level always a full refresh.
   [GridVariation](GridVariation.lean), [GridSelect](GridSelect.lean)
   and [GridJournal](GridJournal.lean) construct the derivative scores,
   five-index marks and selection journals. [TerminalTest](TerminalTest.lean)
   checks strict linear dominance on the stored prefix with its actual
   error plus the chart tolerance. It proves that every passing row
   clears the small-mass cutoff. [GridCount](GridCount.lean) proves the
   count trace and constructs the root witnesses from those rows.
   [Coordinates](Coordinates.lean) rounds the representatives and handles
   inversion.
4. [Generation](Generation.lean) constructs the first journal, evaluates
   the reverse selection at its chosen shift, and runs both counts for
   that pair. [`Traversal.generate`](Generation.lean#L175) produces the [Search](Driver.lean)
   consumed by the correctness proof. [Encoding](Encoding.lean),
   [Estimates](Estimates.lean) and [Output](Output.lean) handle
   duplicate removal, the product and exact origin restoration.

## The translated rows used by recovery

The error is measured in units of the working grid. Selection stores
the original row and controls the error in its constant term and its
derivative together. Counting controls the polynomial itself.

* [Links](Links.lean) composes the changes of coordinates, including
  the derivative scale. [Rows](Rows.lean) identifies the joint norm.
  [Translate](Translate.lean), [Tail](Tail.lean) and [Refresh](Refresh.lean)
  prove the floor and tail allowances at the planned retained lengths.
  A full jump starts from the unshortened full ancestor.
* [Clipping](Clipping.lean) relates the integer score to clipped mass.
  [History](History.lean) constructs a loss record on each strict
  shortening and propagates all earlier records to future descendants.
  [Truncate](Truncate.lean) proves the resulting bound for the actual
  prefix, including derivative indexing and the extra integer unit.
  [BlockError](BlockError.lean) sums the losses at distinct orders.
  The traversal requires no externally supplied loss records.
* [GridDecisions](GridDecisions.lean) transfers the small-mass test
  and disk protection to the chart. [GridExclusion](GridExclusion.lean)
  starts the rounded Graeffe test with the scaled translation error
  and checks the mass and error stopping guards. [GridGap](GridGap.lean)
  proves that a clear disk of radius 20 suffices for acceptance. A
  pass excludes true roots in the closed unit disk, including when
  the stored polynomial has lower degree. [Readout](Readout.lean)
  converts the bounds back to chart units.
* [IntegerProbe](IntegerProbe.lean) verifies the right shifts,
  degree shortcut and iteration over the stored entries.
  [IntegerVisits](IntegerVisits.lean) proves entrywise agreement
  between the traversal and a second realization using integer
  convolution and signed floor division. The latter uses the balanced
  [single-step tree](SingleShift.lean) and the [factorial jump](IntegerJump.lean).
  [IntegerGraeffe](IntegerGraeffe.lean) checks every rounded squaring
  against the even coefficients of a signed convolution.

## Other mathematical results and optional returns

| Topic | Lean modules and scope |
|---|---|
| Tropical height and normalization | [Heights](Heights.lean) and [Normalization](Normalization.lean) prove the affine-majorant and radius formulas and the free-normalization comparison. [`Information.least`](Information.lean#L73) proves that $K_*$ is the least valid envelope multiplier. |
| Sparse quotient test | [Triangular](Triangular.lean), [Diagonals](Diagonals.lean), [Multiplication](Multiplication.lean) and [Sparse](Sparse.lean) derive the matrix bound and pass to repeated roots by continuity. |
| Simultaneous disk transfer | [FactorCalculus](FactorCalculus.lean), [Differential](Differential.lean), [Paths](Paths.lean) and [Disks](Disks.lean) construct the path and integrate the estimate. [LogPath](LogPath.lean) proves the logarithmic alternative. [Rudin](Rudin.lean) and [Sharpness](Sharpness.lean) give the independent-disk lower bound. |
| Paired returns | [`Paired.matching`](Paired.lean#L33) derives the root matching from accepted trials and separation. [`Paired.accept`](Paired.lean#L51) uses the scalar guards for acceptance. [Rounded](Rounded.lean) bounds summation and scalar error under the stated rounding hypotheses. |
| Coefficient returns | [Certificates](Certificates.lean), [Density](Density.lean), [Prefixes](Prefixes.lean), [Ratio](Ratio.lean) and [Anchors](Anchors.lean) check the universal, prefix and suffix, adjacent, integer scan and transport tests. [`ProductTree.product_bound`](Products.lean#L56) constructs the product-tree bound. [`ProductTree.accept`](Products.lean#L89) passes it to the integer scan. |
| Structured inputs | [Tensor](Tensor.lean), [Chunks](Chunks.lean), [Orbits](Orbits.lean) and [Overlap](Overlap.lean) prove the product, seed, displacement and two-contribution estimates under their factor and rounding hypotheses. |
| Paired lifting | [`PairedLift.Route.certified`](PairedRoute.lean#L164) extracts both cores and composes [MassScan](MassScan.lean), [PairedLift](PairedLift.lean), [PairedBlocks](PairedBlocks.lean) and [PairedCost](PairedCost.lean) on inputs passing the coefficient screen. [WordSqrt](WordSqrt.lean) verifies the separate short-table integer square-root algorithm. |
| Explicit output size | [DyadicRecovery.Storage](../DyadicRecovery/Storage.lean) proves the separate significand lower bound. |

## Work and storage

`recovery_accounting` identifies the output of the same execution whose
sweeps enter the cost model. For a family of binary64 inputs of active
degree $n$ at fixed tolerance, `measured_theta` in
[Accounting](Accounting.lean) proves $\Theta(n\log(n+1))$ for
the four sweeps with the computed short-probe degrees.
`recovery_theta` proves the corresponding bound for the geometric
charges in [`Work.words`](Budget.lean#L42). The finite radial lower bound
applies for $n>29L$.
Origin stripping and output of the exact zeros are separate from the
active-row charges.

[Capped](Capped.lean) models a fixed, terminating early-return policy on
the active row. Each success still requires a certificate. At fixed
tolerance and degree cutoff, the policy sees only finitely many binary64
rows. This gives a uniform bound on its charges without assuming a
particular bound. `Capped.declined` ties refusal to the recovery output.
[WorstCase](WorstCase.lean) takes the maximum over all nonzero rows of
the **original** degree $n$. It includes an allowance for scanning the
input and writing the output, the early charges and, on refusal, the
recovery charges. The family $X^n+1$ forces recovery above the cutoff.
`Capped.complete_resources` proves $\Theta(n\log(n+1))$ growing-word
work, $O(n\log^2(n+1))$ indexed bit charges with fast multiplication
and $O(n)$ live words for these maxima.

* [Work](Work.lean) sums the frequencies, radial updates, angular
  allowances and visits. [Precision](Precision.lean) bounds the
  multiscale grid precision. [Bands](Bands.lean), [Jumps](Jumps.lean)
  and [Levels](Levels.lean) sum the depth and jump charges.
* [Convolution](Convolution.lean) proves inversion over the specified
  modular rings, including composite moduli. [Gaussian](Gaussian.lean)
  verifies the padding bound and [Butterfly](Butterfly.lean) proves
  signed recovery by radix-two butterflies. [IntegerProduct](IntegerProduct.lean)
  chooses the transform length and modulus from the operands.
  [Widths](Widths.lean) counts butterflies and bounds modulus padding.
  [RowWidths](RowWidths.lean), [JumpWidths](JumpWidths.lean),
  [SingleWidths](SingleWidths.lean) and [GraeffeWidths](GraeffeWidths.lean)
  prove growing-word bounds. [KernelCalls](KernelCalls.lean) instantiates
  them at the translation and squaring calls.
* [Centers](Centers.lean) and [Probes](Probes.lean) count nearby roots
  with multiplicity. [Potential](Potential.lean), [Apparent](Apparent.lean)
  and [ShortWork](ShortWork.lean) relate a clipped score and the
  per-visit short order to this sum. [GridCost](GridCost.lean)
  discharges `Sample.used` and `Sample.fits` at the reachable centers.
  [Measured](Measured.lean) replaces the potential in the sum with the
  charge computed from those orders. Early single-level moves are
  covered by the early full-level sum.
* [Budget](Budget.lean) combines two selection and two count sweeps.
  Its indexed bit charge uses an allowance of $L G$ per word charge.
  [Storage](Storage.lean) bounds the specified depth-first layout,
  including the paged bitmap, by $O(n+L^2)$ and by $O(n)$ at fixed
  format and tolerance. [Asymptotic](Asymptotic.lean) makes the
  fixed-tolerance constants uniform over binary64 inputs.
  [ResourceBounds](ResourceBounds.lean) ties these charges to the
  returned execution. At fixed tolerance, `live_linear` proves $O(n)$
  and `indexed_log_squared` proves $O(n\log^2(n+1))$ for $G=1$.

## Limits of the result

The mathematical reference and the optimized implementations still
differ in the following respects.

* The reference uses exact chart geometry. It omits optional pruning
  and early polishing and pads the derivative before root squaring.
  It uses the full span of the current block as the bound on remaining
  depth and adds one unit after the integer division in the shortening
  charge. The proofs cover mathematical operations on the resulting
  rows. They do not certify the program's memory accesses, fixed-width
  conversions or branch-by-branch equivalence to Python or C.
* Successful fast attempts have explicit hypotheses. Outward rounding,
  enclosure generation, seed construction, dispatch and agreement with
  the Python and native branches are not established for every input.
* The charge and layout theorems bound explicit mathematical sums.
  They do not prove that the compiled integer primitives attain the
  assigned word, bit or storage costs. No runtime guarantee for executing
  the noncomputable Lean construction follows from these theorems.

## Checking

From the repository root, build and audit the proof modules.

~~~powershell
Push-Location lean
lake build CertifiedRoots
lake env lean Audit.lean
Pop-Location
~~~

[Audit](../../Audit.lean) checks the dependencies of all
project theorems in the import graph and definitions in the
`CertifiedRoots.AllRoots` namespace. It rejects project axioms and dependencies
outside `propext`, `Classical.choice` and `Quot.sound`. Its final
example expands the all-scale inequality into sums of actual
coefficients of $P$ and $Q-P$ at the internal dyadic target. The audit also checks that the
solver still depends on the scheduled traversal, shortening, rounded
screen, selection, count trace and terminal witness.
