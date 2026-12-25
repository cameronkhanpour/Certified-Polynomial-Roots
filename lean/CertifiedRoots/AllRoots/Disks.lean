import CertifiedRoots.AllRoots.Sparse
import Mathlib.Analysis.Complex.RealDeriv
import CertifiedRoots.AllRoots.Differential

/-! Straight factor paths constructed from the endpoints. The caller
supplies neither a derivative nor a sparse-test estimate. -/
noncomputable section
namespace CertifiedRoots.AllRoots
open Polynomial Finset FastStage2 DyadicRecovery.Rows
variable {n : ℕ} {g u D : ℝ}

def straight (r d : Fin n → ℂ) (t : ℝ) (i : Fin n) := r i * (1 + t*d i)

private theorem denominator (d : ℂ) (hd : ‖d‖ ≤ u) (hu : u < 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : 1+(t:ℂ)*d ≠ 0 := by
  have h : ‖(t:ℂ)*d‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (hd.trans_lt hu)
  intro he
  rw [eq_neg_of_add_eq_zero_right he,norm_neg,norm_one] at h
  exact (lt_irrefl _) h

def straightPath (c : ℂ) (r d : Fin n → ℂ) (hu : u < 1) (hd : ∀ i, ‖d i‖ ≤ u)
    (he : (∑ i, ‖d i‖^2)*((n:ℝ)*(n+1)/2) ≤ g^2) :
    FactorPath n (prodPoly c r) (prodPoly c (fun i => r i * (1+d i))) g u where
  a t := prodPoly c (straight r d t)
  v t := ∑ i, C (-(r i*d i)) * lagrangeQ c (straight r d t) i
  d := d
  B t := column c (straight r d t)
  start := by rw [show straight r d 0 = r by funext i; simp [straight]]
  stop := by rw [show straight r d 1 = fun i => r i * (1 + d i) by funext i; simp [straight]]
  deriv j t := by
    apply deriv_factors
    intro i
    have h : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 t := by
      simpa using (hasDerivAt_id' t).ofReal_comp
    simpa [straight] using (((h.mul_const (d i)).const_add 1).const_mul (r i))
  cont j := continuous_velocity c (straight r d) (fun _ i => r i*d i)
    (fun i => by unfold straight; fun_prop) (fun i => continuous_const) j
  components := hd
  energy := he
  rule := by
    intro t ht j _
    rw [finsetSum_coeff]
    refine sum_congr rfl fun i _ => ?_
    have nz := denominator _ (hd i) hu ht
    simp only [column,coeff_C_mul,straight]
    rw [← mul_assoc, mul_neg, mul_left_comm (_ / _) (r i), div_mul_cancel₀ _ nz]
  sparse := fun _ hr t _ s hs w hw => sparse_test hr c (straight r d t) s hs w hw

/-- Simultaneous disk transfer (Theorem 3.2), with optional upper
bounds on both the maximum and the scaled Euclidean norm. -/
theorem disk_transfer (c : ℂ) (r d : Fin n → ℂ) (hg : 0 ≤ g) (gap : g+u < 1)
    (hd : ∀ i, ‖d i‖ ≤ u) (he : (∑ i, ‖d i‖^2)*((n:ℝ)*(n+1)/2) ≤ g^2) :
    Stable n (prodPoly c r) (prodPoly c (fun i => r i * (1+d i))) (g/(1-u-g)) := by
  have hu : u < 1 := by linarith
  have pos : 0 < 1-u-g := by linarith
  apply ((straightPath c r d hu hd he).motion hg hu).transfer hg hu pos
  exact (mul_div_cancel₀ _ pos.ne').symm.le

/-- A relative disk matching handles zero by forcing the returned
point to be zero. No division by a possibly zero root is required
in the statement. -/
theorem relative_motion {r z : Fin n → ℂ} {e : Fin n → ℝ}
    (nn : ∀ i, 0 ≤ e i) (matchDisk : ∀ i, ‖z i - r i‖ ≤ e i * ‖r i‖) :
    ∃ d : Fin n → ℂ, z = (fun i => r i * (1+d i)) ∧ ∀ i, ‖d i‖ ≤ e i := by
  refine ⟨fun i => (z i-r i)/r i,?_,?_⟩
  · funext i
    by_cases h : r i = 0
    · have a := matchDisk i
      simpa [h] using a
    · rw [mul_add,mul_one,mul_div_cancel₀ _ h]
      ring
  · intro i
    by_cases h : r i = 0
    · simpa [h] using nn i
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr h)]
    exact matchDisk i

def energy (e : Fin n → ℝ) :=
  Real.sqrt ((∑ i, (e i)^2)*((n:ℝ)*(n+1)/2))

lemma energy_sq (e : Fin n → ℝ) :
    energy e ^ 2 = (∑ i, (e i)^2)*((n:ℝ)*(n+1)/2) :=
  Real.sq_sqrt (by positivity)

lemma component_le_energy (e : Fin n → ℝ) (i : Fin n) : e i ≤ energy e := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  exact (single_le_sum (f:=fun j => (e j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans
    (le_mul_of_one_le_right (by positivity) (by nlinarith))

/-- Scalar check used by the paired solver. The inequality is written
in squared form so an outward bound needs no exact square root. -/
theorem disk_guard (c : ℂ) (r z : Fin n → ℂ) (e : Fin n → ℝ)
    (nn : ∀ i, 0 ≤ e i) (matchDisk : ∀ i, ‖z i - r i‖ ≤ e i * ‖r i‖)
    (hd : 0 ≤ D) (small : D ≤ 1/64)
    (checked : 4*((n:ℝ)+1)^2 * ∑ i, (e i)^2 ≤ D^2) :
    Stable n (prodPoly c r) (prodPoly c z) (3*D/8) := by
  obtain ⟨d,rfl,bound⟩ := relative_motion nn matchDisk
  have hg : 0 ≤ energy e := Real.sqrt_nonneg _
  have he : 8 * energy e ^ 2 ≤ D^2 := by
    rw [energy_sq]
    exact le_trans (by
      have : 0 ≤ 4*((n:ℝ)+1) * ∑ i, (e i)^2 := by positivity
      linarith) checked
  have hu : energy e < 1 := by nlinarith
  have step : (∑ i, ‖d i‖^2)*((n:ℝ)*(n+1)/2) ≤ energy e ^ 2 := by
    rw [energy_sq]
    exact mul_le_mul_of_nonneg_right (sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (bound i) _) (by positivity)
  exact ((straightPath c r d hu (fun i => (bound i).trans (component_le_energy e i))
    step).motion hg hu).disk hg le_rfl hd small he

end CertifiedRoots.AllRoots
