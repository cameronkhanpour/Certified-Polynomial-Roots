import CertifiedRoots.DyadicRecovery.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Analytic error of the ring models

This part has no floating-point assumptions. Work on the exact
demodulated row c_i ω^i and compare the degree-n value with the
computed short model, including truncation in frequency, Taylor
degree, and an allowance per recovered coefficient.
-/

namespace CertifiedRoots.DyadicRecovery.Ring

open Polynomial Finset
noncomputable section

lemma expanded (x : ℝ) {i s : ℕ} (h₀ : 0 ≤ 1+x) (h : i*x ≤ s) :
    (1+x)^i ≤ 2^(2*s) := by
  have e : 1+x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc
    _ ≤ (Real.exp x)^i := pow_le_pow_left₀ h₀ e _
    _ = Real.exp (i*x) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp ((s:ℝ)*1) := Real.exp_le_exp.mpr (by simpa using h)
    _ = (Real.exp 1)^s := Real.exp_nat_mul _ _
    _ ≤ _ := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_three]) _

lemma contracted {i A : ℕ} {σ : ℝ} (hs : 0 < σ) (h₀ : 0 ≤ 1-5/(6*σ))
    (hi : (A:ℝ)*σ ≤ i) :
    (1-5/(6*σ))^i ≤ 1/(2:ℝ)^A := by
  have e : 1-5/(6*σ) ≤ Real.exp (-5/(6*σ)) := by
    rw [neg_div,sub_eq_add_neg,add_comm]
    exact Real.add_one_le_exp _
  have u : (i:ℝ)*(-5/(6*σ)) ≤ -((A:ℝ)*Real.log 2) := by
    have v : (A:ℝ) * Real.log 2 ≤ A * (5/6:ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
    apply le_trans _ (neg_le_neg v)
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  calc
    _ ≤ Real.exp (-5/(6*σ))^i := pow_le_pow_left₀ h₀ e _
    _ = Real.exp ((i:ℝ)*(-5/(6*σ))) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := (Real.exp_le_exp.mpr u).trans_eq (by
      rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num),one_div])

lemma degree_ratio {d A : ℕ} (h : 6*A ≤ 7*d) :
    (4/9:ℝ)^d ≤ 1/2^A := by
  have ha : ((4/9:ℝ)^d)^6 ≤ (1/2^A)^6 := by
    rw [← pow_mul,mul_comm d 6,pow_mul,one_div,inv_pow,← pow_mul (2:ℝ) A 6,mul_comm A 6]
    refine (pow_le_pow_left₀ (by positivity) tail_ratio.le d).trans ?_
    rw [← pow_mul,one_div,inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)
  by_contra! hh
  exact (not_lt_of_ge ha) (pow_lt_pow_left₀ hh (by positivity) (by decide))

/-- Evaluate any discarded suffix using a majorant on the same indices. -/
theorem omitted {n d : ℕ} (hd : d ≤ n) (f : ℕ → ℂ) (v : ℕ → ℝ)
    (h : ∀ j ≤ n, d < j → ‖f j‖ ≤ v j) :
    ‖(∑ j ∈ range (n+1), f j) - ∑ j ∈ range (d+1), f j‖ ≤
      ∑ j ∈ range (n+1) \ range (d+1), v j := by
  have hs := sum_sdiff (f := f) (range_mono (Nat.succ_le_succ hd))
  rw [← hs,add_sub_cancel_right]
  exact (norm_sum_le ..).trans (Finset.sum_le_sum fun j hj =>
    h _ (by simp at hj; omega) (by simp at hj; omega))

lemma majorant {n d : ℕ} (hd : d ≤ n) (f : ℕ → ℂ) (v : ℕ → ℝ)
    (hv : ∀ i, 0 ≤ v i) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ j ≤ n, d < j → ‖f j‖ ≤ e*v j) :
    ‖(∑ j ∈ range (n+1), f j) - ∑ j ∈ range (d+1), f j‖ ≤
      e * ∑ j ∈ range (n+1), v j := by
  refine (omitted hd f _ h).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i _ _ => hv i)) he

/-- Weighted mass of a complete Taylor row. No loss from counting
coefficients before the truncation. -/
lemma weighted (a : ℕ → ℂ) (K : ℕ) (r : ℂ) {h R : ℝ} (hh : 0 ≤ h) (hr : 0 ≤ R) :
    (∑ j ∈ range (K+1), ‖jet a K r h j‖ * R^j) ≤
      ∑ i ∈ range (K+1), ‖a i‖ * (h*R + ‖r‖)^i := by
  let term (j i : ℕ) := ‖a i‖ * ((h*R)^j * ‖r‖^(i-j) * (i.choose j : ℝ))
  calc
    _ ≤ ∑ j ∈ range (K+1), ∑ i ∈ range (K+1), term j i := by
      refine Finset.sum_le_sum fun j _ => ?_
      unfold jet
      refine (mul_le_mul_of_nonneg_right (norm_sum_le ..) (by positivity : 0 ≤ R^j)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [term,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg hh,mul_pow]
      exact le_of_eq (by ring)
    _ = _ := by
      rw [sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      unfold term
      rw [← Finset.mul_sum,padded_binomial _ _ (Nat.le_of_lt_succ (mem_range.mp hi))]

lemma weighted_bound {n K U : ℕ} (a : ℕ → ℂ) (r : ℂ) {h R S : ℝ}
    (hh : 0 ≤ h) (hr : 0 ≤ R) (hK : K ≤ n)
    (ha : (∑ i ∈ range (n+1), ‖a i‖) ≤ S)
    (he : ∀ i ≤ K, (h*R + ‖r‖)^i ≤ 2^U) :
    (∑ j ∈ range (K+1), ‖jet a K r h j‖ * R^j) ≤ 2^U*S := by
  refine (weighted a K r hh hr).trans ?_
  have hv : (∑ i ∈ range (K+1), ‖a i‖) ≤ S :=
    (Finset.sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hK))
      (fun i _ _ => norm_nonneg (a i))).trans ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (2:ℝ)^U))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (he _ (Nat.le_of_lt_succ (mem_range.mp hi))) (norm_nonneg _)

lemma prefix_error {T d : ℕ} (f v : ℕ → ℂ) (hd : d < 2^T)
    {e : ℝ} (he : 0 ≤ e) (hc : ∀ j ≤ d, ‖f j - v j‖ ≤ e)
    {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖(∑ j ∈ range (d+1), f j*x^j) - (model v d).eval x‖ ≤ 2^T*e := by
  rw [eval_model, ← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ range (d+1), e := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← sub_mul,norm_mul,norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans
        (hc _ (Nat.le_of_lt_succ (mem_range.mp hi)))
    _ = ((d:ℝ)+1)*e := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hd) he

end
end CertifiedRoots.DyadicRecovery.Ring
