import CertifiedRoots.DyadicRecovery.Uniform
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Distant roots and coefficient mass

A single induction over linear factors handles the radius-sixteen
exclusion bound and the derivative factor on a counted ancestor.
-/

namespace CertifiedRoots.DyadicRecovery

open Finset Polynomial

noncomputable def mass (d : ℕ) (s : ℝ) (p : ℂ[X]) : ℝ :=
  ∑ j ∈ range (d+1), ‖p.coeff j‖ * s^j

lemma mass_nonneg (d : ℕ) {s : ℝ} (hs : 0 ≤ s) (p : ℂ[X]) : 0 ≤ mass d s p := by
  unfold mass
  positivity

lemma mass_factor (q : ℂ[X]) (z : ℂ) {d : ℕ} (hq : q.natDegree ≤ d)
    {s : ℝ} (hs : 0 ≤ s) :
    mass (d+1) s ((X-C z)*q) ≤ (s+‖z‖)*mass d s q := by
  have hx : mass (d+1) s (X*q) = s*mass d s q := by
    unfold mass
    rw [Finset.sum_range_succ', coeff_X_mul_zero, norm_zero, zero_mul, add_zero,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_X_mul, pow_succ]
    ring
  have hc : mass (d+1) s (C z*q) = ‖z‖*mass d s q := by
    unfold mass
    rw [Finset.sum_range_succ, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < d+1),
      mul_zero, norm_zero, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_C_mul, norm_mul, mul_assoc]
  rw [sub_mul, add_mul, ← hx, ← hc]
  unfold mass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [coeff_sub, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_sub_le ..) (by positivity)

private lemma mass_constant {p : ℂ[X]} (hp : p.natDegree = 0) (w : ℂ) (d : ℕ) (s : ℝ) :
    mass d s p = ‖p.eval w‖ := by
  rw [eq_C_of_natDegree_eq_zero hp, eval_C]
  unfold mass
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp
  intro j _ hj
  simp [coeff_C, hj]

/-- Each factor pays a fraction τ of its radius-s coefficient majorant. -/
theorem mass_bound (p : ℂ[X]) {d : ℕ} (hp : p.natDegree ≤ d)
    (w : ℂ) {s τ : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ τ) (ht' : τ ≤ 1)
    (h : ∀ z : ℂ, p.eval z = 0 → τ*(s+‖z‖) ≤ ‖w-z‖) :
    τ^d * mass d s p ≤ ‖p.eval w‖ := by
  induction d generalizing p with
  | zero =>
    rw [mass_constant (by omega : p.natDegree = 0) w, pow_zero, one_mul]
  | succ d ih =>
    by_cases hc : p.natDegree = 0
    · rw [mass_constant hc w]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht ht')
    have hp0 : p ≠ 0 := by rintro rfl; simp at hc
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root p (by
      intro he
      exact hc (by simp [natDegree, he]))
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hz
    have hq0 : q ≠ 0 := by rintro rfl; simp [hq] at hp0
    have hn : q.natDegree ≤ d := by
      rw [hq, natDegree_mul (X_sub_C_ne_zero _) hq0, natDegree_X_sub_C] at hp
      omega
    have hh := ih q hn (by
      intro a ha
      apply h a
      rw [hq, eval_mul, ha, mul_zero])
    have hl := h z hz
    rw [hq, eval_mul, eval_sub, eval_X, eval_C, norm_mul, pow_succ]
    calc
      _ ≤ τ^d*τ*((s+‖z‖)*mass d s q) :=
        mul_le_mul_of_nonneg_left (mass_factor q z hn hs) (by positivity)
      _ = τ*(s+‖z‖)*(τ^d*mass d s q) := by ring
      _ ≤ _ := mul_le_mul hl hh (mul_nonneg (by positivity) (mass_nonneg _ hs _)) (norm_nonneg _)

theorem distant_constant (p : ℂ[X]) {d : ℕ} (hp : p.natDegree ≤ d)
    (h : ∀ z : ℂ, p.eval z = 0 → 16 ≤ ‖z‖) :
    (16/17:ℝ)^d * (∑ j ∈ range (d+1), ‖p.coeff j‖) ≤ ‖p.coeff 0‖ := by
  rw [coeff_zero_eq_eval_zero]
  have hm := mass_bound p hp 0 (s := 1) (τ := 16/17) (by norm_num) (by norm_num)
    (by norm_num) (by
      intro z hz
      rw [zero_sub, norm_neg]
      linarith [h z hz])
  simpa [mass] using hm

theorem ancestor_derivative (p : ℂ[X]) {d u : ℕ} (hp : p.natDegree ≤ d) (hu : d ≤ 16*u)
    (h : ∀ z : ℂ, p.eval z = 0 → 41/2 ≤ ‖z‖) {w : ℂ} (hw : ‖w‖ ≤ 3/8) :
    (1/2:ℝ)^u * mass d (1/2) p ≤ ‖p.eval w‖ := by
  refine (mul_le_mul_of_nonneg_right (ancestor_power d u hu)
    (mass_nonneg d (by norm_num : (0:ℝ) ≤ 1/2) p)).trans ?_
  refine mass_bound p hp w (by norm_num) (by norm_num) (by norm_num) ?_
  intro z hz
  have hb := norm_sub_le w (w-z)
  rw [sub_sub_cancel] at hb
  linarith [h z hz]

end CertifiedRoots.DyadicRecovery
