import CertifiedRoots.AllRoots.GridTree

/-! Discharge both hypotheses of the apparent-degree sum on the
computed tree. Unvisited addresses do not contribute to the sum. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Grid.Tree
open Polynomial Finset DyadicRecovery.Plan Traversal
open scoped Classical
variable {a : Input} {g n : ℕ} {sel : Bool} {V : ℂ[X]} (t : Tree a g sel V)

def sampleAt (n : ℕ) (c : ℂ) : Work.Sample :=
  if h : ∃ j ∈ cells t.branch n, center n j = c then
    (t.state n (Classical.choose h)).billed a g t.stop sel n
  else ⟨0,0,0,0⟩

theorem paid (hn : n ≤ t.stop) {c : ℂ} (hc : c ∈ Work.centers t.pass n) :
    (t.sampleAt n c).used a g (a.degree g) n ∧
      ((t.sampleAt n c).q ≠ 0 → ∃ z, (t.sampleAt n c).fits (a.degree g)
        (Work.shift t.pass.p c (Work.radius n) z)) := by
  have h : ∃ j ∈ cells t.branch n, center n j = c := mem_image.mp hc
  rw [sampleAt,dite_eq_left h]
  obtain ⟨hj,eq⟩ := Classical.choose_spec h
  have paid := (t.valid hn hj).paid t.limit
  dsimp only at paid
  rw [eq] at paid
  exact paid

theorem short_work (hv : a.Valid g) (hm : t.stop ≤ a.m g+7) :
    Work.shortWork a g t.stop t.pass t.sampleAt ≤
      75000 * (Work.probeConstant * (a.degree g * (a.L:ℝ))) :=
  Work.shortWork_le hv hm t.pass t.sampleAt
    (fun _ hn _ hc => (t.paid hn hc).1) (fun _ hn _ hc => (t.paid hn hc).2)

end CertifiedRoots.AllRoots.Grid.Tree
