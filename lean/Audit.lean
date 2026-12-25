import CertifiedRoots.AllRoots
import Lean.Util.CollectAxioms

/-! Run after `lake build CertifiedRoots.AllRoots`. Audit every theorem from the
project imported by the practical entry point, and its solver definitions. -/
open Lean

run_cmd do
  let env ← getEnv
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut modules : Nat := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    unless (`CertifiedRoots).isPrefixOf modName do continue
    modules := modules + 1
    for c in data.constants do
      if let .axiomInfo _ := c then
        throwError "Project axiom {c.name} in {modName}"
      unless c.isTheorem || (`CertifiedRoots.AllRoots).isPrefixOf c.name do continue
      for dep in ← Lean.collectAxioms c.name do
        unless permitted.contains dep do
          throwError "Unexpected axiom {dep} in {c.name} from {modName}"
      checked := checked + 1
  if checked == 0 then throwError "No project declarations were found"
  logInfo m!"Verified dependencies of {checked} declarations across {modules} practical imports."

/- Catch a regression to an exact-translation search even if the
external theorem statements and their axiom sets stay unchanged. -/
run_cmd do
  let env ← getEnv
  let mut pending := [``CertifiedRoots.AllRoots.run]
  let mut used : NameSet := {}
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if used.contains n then continue
    used := used.insert n
    let some decl := env.find? n | continue
    let some body := decl.value? true | continue
    for dep in body.getUsedConstants do
      if (`CertifiedRoots.AllRoots).isPrefixOf dep then pending := dep :: pending
  for n in [``CertifiedRoots.AllRoots.Grid.visit, ``CertifiedRoots.AllRoots.Grid.Row.probe,
      ``CertifiedRoots.AllRoots.Grid.Screening.clear, ``CertifiedRoots.AllRoots.Grid.select,
      ``CertifiedRoots.AllRoots.Grid.trace, ``CertifiedRoots.AllRoots.Grid.witness, ``CertifiedRoots.AllRoots.Grid.Row.linear] do
    unless used.contains n do throwError "The recovery path no longer uses {n}"
  logInfo "Checked the scheduled translations, screens and rounded traces in run."

/- The public recovery statement, expanded through to the actual
coefficient sums. In particular there is no trace or separation input. -/
open CertifiedRoots.AllRoots Polynomial Finset

example {P : ℂ[X]} (hp : P ≠ 0) (row : BinaryRow P) {ε : ℝ}
    (he : 0 < ε) (hu : ε < 1) :
    let z := run hp row he hu []
    let Q := C P.leadingCoeff * (z.map fun w => X-C w).prod
    z.length = P.natDegree ∧ (∀ w ∈ z, Dyadic w) ∧
    Q.natDegree = P.natDegree ∧ Q.roots = (z : Multiset ℂ) ∧
    ∀ R : ℝ, 0 < R → ∀ k ≤ P.natDegree+1,
      ∃ a ⊆ range (P.natDegree+1), a.card = k ∧
        (∀ b ⊆ range (P.natDegree+1), b.card = k →
          ∑ i ∈ b, ‖P.coeff i‖ * R^i ≤ ∑ i ∈ a, ‖P.coeff i‖ * R^i) ∧
        ∀ s ⊆ range (P.natDegree+1), s.card = k →
          ∑ i ∈ s, ‖(Q-P).coeff i‖ * R^i ≤
            (1/2^bits he) * ∑ i ∈ a, ‖P.coeff i‖ * R^i := by
  obtain ⟨enc,cert,deg,roots⟩ := recovery_correct hp row he hu
  refine ⟨cert.length,enc,deg,roots,?_⟩
  intro R hr k hk
  exact (recovery_precision hp row he hu).uniform.largest (by positivity) hr hk
