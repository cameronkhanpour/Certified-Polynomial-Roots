import CertifiedRoots.AllRoots.Transform
import CertifiedRoots.AllRoots.Cutoff

/-! Finite radial updates, pretransform folding, and reconstruction
at a direction of the ring, including wraparound for K ≥ M. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Transform
open Finset DyadicRecovery DyadicRecovery.Conversion
variable {r μ v : ℝ} {K k j s T a : ℕ} {ω : ℂ}

def exactEntry (r μ : ℝ) (k j : ℕ) := μ^j * r^(k-j) * (k.choose j:ℝ)

lemma step (r μ : ℝ) (k j : ℕ) :
    exactEntry r μ (k+1) j = Fold.step r μ (exactEntry r μ k) j := by
  cases j with
  | zero => simp [exactEntry,Fold.step,pow_succ,mul_comm]
  | succ j =>
    simp only [Fold.step,exactEntry,Nat.succ_ne_zero,ite_false,Nat.sub_zero,
      Nat.succ_sub_succ_eq_sub,Nat.choose_succ_succ,Nat.cast_add,Nat.succ_eq_add_one]
    by_cases h : j < k
    · rw [show k-j = k-(j+1)+1 by omega,pow_succ r,pow_succ μ]
      ring
    · rw [Nat.choose_eq_zero_of_lt (show k < j+1 by omega),Nat.cast_zero,pow_succ μ]
      ring

def weights (r μ v : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun j => if j = 0 then 1 else 0
  | k+1 => fun j => v * ⌊Fold.step r μ (weights r μ v k) j/v⌋

lemma start (r μ v : ℝ) (j : ℕ) : weights r μ v 0 j = exactEntry r μ 0 j := by
  cases j <;> simp [weights,exactEntry]

lemma accumulate (hr : 0 ≤ r) (hμ : 0 ≤ μ) (hv : 0 < v)
    (hg : (r+μ)^K ≤ 2^s) (ht : K < 2^T) (hk : k ≤ K) (j : ℕ) :
    |weights r μ v k j - exactEntry r μ k j| ≤ 2^(T+s)*v := by
  have bound : (max 1 (r+μ))^K ≤ 2^s := by
    rcases le_total 1 (r+μ) with h|h
    · rwa [max_eq_right h]
    · rw [max_eq_left h,one_pow]; exact one_le_pow₀ (by norm_num)
  exact Fold.radial _ _ hr hμ (le_max_left 1 (r+μ)) (le_max_right ..) hv bound ht
    (fun j _ => start r μ v j) (fun k _ j _ => step r μ k j)
    (fun k _ j _ => by rw [weights]) hk le_rfl

lemma weight_le (hr : 0 ≤ r) (hμ : 0 ≤ μ) (hg : (r+μ)^K ≤ 2^s) (hk : k ≤ K) (j : ℕ) :
    ‖(exactEntry r μ k j:ℂ)‖ ≤ 2^s := by
  have bound : (r+μ)^k ≤ 2^s := by
    rcases le_total 1 (r+μ) with h|h
    · exact (pow_le_pow_right₀ h hk).trans hg
    · exact (pow_le_one₀ (by positivity) h).trans (one_le_pow₀ (by norm_num))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ exactEntry r μ k j by
    unfold exactEntry; positivity)]
  by_cases hj : j ≤ k
  · rw [add_comm,add_pow] at bound
    exact (single_le_sum (f:=fun i => exactEntry r μ k i)
      (fun i _ => by unfold exactEntry; positivity) (mem_range.mpr (Nat.lt_succ_of_le hj))).trans bound
  · simp [exactEntry,Nat.choose_eq_zero_of_lt (lt_of_not_ge hj)]

def bucket (a k : ℕ) : Fin (2^a) := ⟨k%2^a,Nat.mod_lt _ (by positivity)⟩
def fold (a K : ℕ) (x : ℕ → ℂ) (j : ℕ) := Fold.folded x (bucket a) K (bucket a j)

lemma fold_fin (a K : ℕ) (x : ℕ → ℂ) (j : Fin (2^a)) :
    fold a K x j.val = Fold.folded x (bucket a) K j := by
  rw [fold,show bucket a j.val = j by exact Fin.ext (Nat.mod_eq_of_lt j.isLt)]

lemma fold_mass (a K : ℕ) (x : ℕ → ℂ) :
    mass a (fold a K x) = ∑ j, ‖Fold.folded x (bucket a) K j‖ := by
  rw [mass,←Fin.sum_univ_eq_sum_range]
  simp only [fold_fin]

lemma fold_value (x : ℕ → ℂ) (K : ℕ) (hω : ω^(2^a:ℕ) = 1) :
    value a (fold a K x) ω = ∑ i ∈ range (K+1), x i * ω^i := by
  have eq (i : ℕ) : ω^(bucket a i).val = ω^i := by
    conv => rhs; rw [←Nat.mod_add_div i (2^a),pow_add,pow_mul,hω,one_pow,mul_one]
    rfl
  rw [value,←Fin.sum_univ_eq_sum_range,←sum_fiberwise _ (bucket a) (fun i => x i*ω^i)]
  apply sum_congr rfl
  intro j _
  rw [fold_fin,Fold.folded,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [←(mem_filter.mp hi).2,eq]

lemma exact_jet (x : ℕ → ℂ) (K : ℕ) (hω : ω^(2^a:ℕ) = 1) (r μ : ℝ) (j : ℕ) :
    value a (fold a K (fun k => x k*exactEntry r μ k j)) ω =
      jet (fun k => x k*ω^k) K r μ j := by
  rw [fold_value _ _ hω,jet]
  refine sum_congr rfl fun i _ => ?_
  unfold exactEntry
  push_cast
  ring

end CertifiedRoots.AllRoots.Transform
