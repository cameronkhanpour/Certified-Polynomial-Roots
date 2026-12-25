import CertifiedRoots.AllRoots.Rounded
import CertifiedRoots.BoundsEnclose

/-! From local Newton trials, separation and rounded scalars to a
successful disk attempt. No ordering of the input roots is assumed. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Paired
open Finset Polynomial Bounds Bounds.Enclose
variable {n : ℕ} {p : ℂ[X]} {z : Fin n → ℂ} {e : Fin n → ℝ}
  {ε D x y a : ℝ}

/-- Disjoint physical images, including the projection and cell tests. -/
def Separated (t : Fin n → Trial) := ∀ i j, i ≠ j →
  ∀ v ∈ area (t i), ∀ w ∈ area (t j), (t i).physical v ≠ (t j).physical w

theorem projection (t : Fin n → Trial) (proj : ℂ → ℝ) (key : Fin n → ℝ) (g : ℝ)
    (width : ∀ i, ∀ v ∈ area (t i), |proj ((t i).physical v)-key i| ≤ g/2)
    (gap : ∀ i j, i ≠ j → g < |key i-key j|) : Separated t := by
  intro i j hij v hv w hw eq
  have hi := abs_le.mp (width i v hv)
  have hj := abs_le.mp (width j w hw)
  rw [eq] at hi
  exact (gap i j hij).not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem cells (t : Fin n → Trial) (c : Fin n → ℂ) (r : Fin n → ℝ)
    (width : ∀ i, ∀ v ∈ area (t i), dist ((t i).physical v) (c i) ≤ r i)
    (gap : ∀ i j, i ≠ j → r i+r j < dist (c i) (c j)) : Separated t := by
  intro i j hij v hv w hw eq
  have hi := width i v hv
  rw [eq,dist_comm] at hi
  exact (gap i j hij).not_ge ((dist_triangle ..).trans (add_le_add hi (width j w hw)))

theorem matching (t : Fin n → Trial) (hp : p ≠ 0) (hn : p.natDegree = n)
    (trials : ∀ i, Enclose.Accepted (t i) p (z i) (e i)) (sep : Separated t) :
    ∃ r : Fin n → ℂ, p = FastStage2.prodPoly (p.coeff n) r ∧
      ∀ i, ‖z i-r i‖ ≤ e i*‖r i‖ := by
  have hit (i) : ∃ v ∈ area (t i), (t i).val v = 0 := by
    have h := trials i
    exact Enclose.disk h.radius h.step h.der h.slope h.curve h.guard h.error h.total h.bound h.diff
  choose v hv hz using hit
  let r := fun i => (t i).physical (v i)
  have root (i) : p.eval (r i) = 0 := (trials i).root _ (hv i) (hz i)
  have inj : Function.Injective r := fun i j eq =>
    Classical.byContradiction fun h => sep i j h _ (hv i) _ (hv j) eq
  refine ⟨r,?_,fun i => (trials i).rounding _ (hv i)⟩
  rw [show p.coeff n = p.leadingCoeff by rw [← hn,coeff_natDegree]]
  exact (LocalDisk.product hp hn root inj).symm

/-- The final comparison may be rounded up, including a nextafter
step. Its lower bound is all that is used. -/
def accept (t : Fin n → Trial) (hp : p ≠ 0) (hn : p.natDegree = n)
    (trials : ∀ i, Enclose.Accepted (t i) p (z i) (e i)) (sep : Separated t)
    (encoded : ∀ i, Dyadic (z i)) (nn : ∀ i, 0 ≤ e i) (lim : n ≤ 2^20)
    (s : Squares e univ x) (root : lower (Real.sqrt x) y)
    (scale : lower (guard*(2*((n:ℝ)+1))) a) (final : lower (a*y) D)
    (small : D ≤ 1/64) {b : ℝ} (outward : 3*D/8 ≤ b) (budget : b ≤ ε) :
    AllRoots.Accepted n p ε where
  points := List.ofFn z
  length := List.length_ofFn
  encoded := by
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact encoded i
  test := by
    obtain ⟨r,factor,err⟩ := matching t hp hn trials sep
    have h := scalar lim s root scale final
    exact .disks _ r z e factor (as_list ..) nn err h.1 small h.2 (outward.trans budget)

end CertifiedRoots.AllRoots.Paired
