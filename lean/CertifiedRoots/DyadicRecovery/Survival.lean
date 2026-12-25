import CertifiedRoots.DyadicRecovery.Uniform

/-!
# Why a covered square reaches the last test

The approximate polynomial has a zero near every covered true zero.
At any scale used in counting it also has a coefficient mass bounded
below. These two facts preclude a successful zero exclusion and a
valid low-mass discard, respectively.
-/

namespace CertifiedRoots.DyadicRecovery

open Finset Polynomial

lemma model_remainder (c : ℕ → ℂ) {d : ℕ} (hd : 0 < d)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(model c d).eval z - c 1*z‖ ≤ ‖c 0‖ +
    ∑ j ∈ ((range (d+1)).erase 1).erase 0, ‖c j‖ := by
  have h1 : 1 ∈ range (d+1) := by simp; omega
  have h0 : 0 ∈ (range (d+1)).erase 1 := by simp
  rw [eval_model, ← Finset.sum_erase_add _ _ h1, ← Finset.sum_erase_add _ _ h0,
    pow_one, add_sub_cancel_right, pow_zero, mul_one, add_comm]
  refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

/-- Shrink the test circle without computing any coefficients at the
smaller scale. -/
lemma model_zero (c : ℕ → ℂ) {d : ℕ} (hd : 0 < d)
    (h : 32 * (‖c 0‖ + (∑ j ∈ ((range (d+1)).erase 1).erase 0, ‖c j‖)) < ‖c 1‖) :
    ∃ z : ℂ, ‖z‖ < 1/32 ∧ (model c d).eval z = 0 := by
  let q := (model c d).comp (C (1/32:ℂ)*X)
  have he (z : ℂ) : q.eval z = (model c d).eval (1/32*z) := by
    simp [q]
  have hc : ‖(1/32:ℂ)‖ = (1/32:ℝ) := by norm_num
  have hstrict (z : ℂ) (hz : ‖z‖ = 1) :
      ‖q.eval z - c 1*(1/32)*z‖ < ‖c 1*(1/32)‖ := by
    rw [he, mul_assoc, norm_mul, hc]
    refine (model_remainder c hd ?_).trans_lt (by linarith)
    rw [norm_mul, hc, hz]
    norm_num
  obtain ⟨z,hz,h0,_⟩ := linear_disk hstrict
  refine ⟨1/32*z, ?_, (he z).symm.trans h0⟩
  rw [norm_mul, hc]
  linarith

/-- Coefficient mass at any ancestor scale dominates the derivative
at a point of its half disk, multiplied by the scale. -/
lemma mass_lower (a : ℕ → ℂ) (d : ℕ) (w r : ℂ) {R : ℝ} (hR : 0 < R)
    (hw : ‖r-w‖ ≤ 3*R/8) :
    ‖(derivative (model a d)).eval r‖*R ≤ ∑ j ∈ range (d+1), ‖jet a d w R j‖ := by
  let c := jet a d w R
  let u := (r-w)/(R:ℂ)
  have hu : ‖u‖ ≤ 1/2 := by
    unfold u
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_le_iff₀ hR]
    linarith
  have he : ‖(derivative (model c d)).eval u‖ = ‖(derivative (model a d)).eval r‖*R := by
    unfold c u
    rw [local_slope, at_scale hR, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  rw [← he]
  have hs : (derivative (model c d)).eval u =
      ∑ j ∈ range (d+1), c j * (j:ℂ) * u^(j-1) := by
    simp only [model, map_sum, eval_finsetSum, derivative_C_mul_X_pow, eval_mul,
      eval_C, eval_pow, eval_X]
  rw [hs]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, mul_assoc]
  exact mul_le_of_le_one_right (norm_nonneg _) (slope_factor j hu)


/-- One nearby model zero works simultaneously for every ancestor. -/
theorem survive_count (p : ℂ[X]) (a : ℕ → ℂ) (r : ℂ)
    {d m J D T : ℕ} {R : ℝ} (h1 : 0 < d) (hd : d ≤ 2^T)
    (hm : J+D+30 ≤ m) (ht : T+6 ≤ D)
    (hmass : (∑ i ∈ range (d+1), ‖a i‖)*((2:ℝ)^T)^2 ≤ 2^D)
    (hr : p.eval r = 0) (hu : ‖r‖ ≤ 1) (hdomain : ‖r‖+1/(2:ℝ)^(T+6) ≤ R)
    (ha : 1/(2:ℝ)^J ≤ ‖(derivative p).eval r‖) :
    let h := 1/(2:ℝ)^m
    let ξ := 1/(2:ℝ)^(m+J+20)
    (∀ z : ℂ, ‖z‖ ≤ R → ‖p.eval z - (model a d).eval z‖ ≤ ξ) →
    ∃ x : ℂ, (model a d).eval x = 0 ∧ ‖x-r‖ < h/32 ∧
      ∀ (w : ℂ) (s : ℝ), h ≤ s → ‖r-w‖ ≤ 3*s/8 →
        ‖x-w‖ < s/2 ∧
        ‖(derivative p).eval r‖*s/2 ≤ ∑ j ∈ range (d+1), ‖jet a d w s j‖ := by
  intro h ξ he
  let α := ‖(derivative p).eval r‖
  let β := ‖(derivative (model a d)).eval r‖
  let c := jet a d r h
  let Q := 2^D*h^2
  have ha' : 0 < α := lt_of_lt_of_le (by positivity) ha
  have hh : 0 < h := by unfold h; positivity
  have hs : 0 < 1/(2:ℝ)^(T+6) := by positivity
  obtain ⟨hq,hx,hδ⟩ := linear_slack (m := m) (C := D) (T := T) (by omega) (by omega) ha
  change Q ≤ α*h/2^24 at hq
  change ξ ≤ α*h/2^20 at hx
  change 2^(T+6)*h*ξ ≤ ξ at hδ
  have hslope : |β-α| ≤ 2^(T+6)*ξ := by
    simpa only [div_div_eq_mul_div, div_one, mul_comm ξ] using
      chart_derivative p (model a d) r hs hdomain he
  have hb : α/2 ≤ β := by
    have hder := mul_le_mul_of_nonneg_right (abs_le.mp hslope).1 hh.le
    apply le_of_mul_le_mul_right _ hh
    linarith [mul_pos ha' hh]
  have htail : (∑ j ∈ ((range (d+1)).erase 1).erase 0, ‖c j‖) ≤ 32*Q :=
    jet_tail a d r hd (by omega) (by linarith) hmass
  have hc0 : ‖c 0‖ ≤ ξ + 32*Q := by
    have he0 : ‖(model c d).eval 0‖ ≤ ξ := by
      unfold c
      rw [model_jet, eval_comp]
      simpa [hr] using he r (by linarith)
    have he1 := constant_error c h1 (by simp : ‖(0:ℂ)‖ ≤ 1)
    simp only [norm_zero, mul_zero, add_zero] at he1
    linarith
  have hc1 : β*h - 32*Q ≤ ‖c 1‖ := by
    have hs' : ‖(derivative (model c d)).eval 0‖ = β*h := by
      unfold c β
      rw [local_slope, mul_zero, add_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hh]
    have hd' := (abs_norm_sub_norm_le ..).trans
      ((linear_error c h1 (by norm_num : ‖(0:ℂ)‖ ≤ 1/2)).trans htail)
    rw [hs', abs_le] at hd'
    linarith
  obtain ⟨z,hz,h0⟩ := model_zero c h1 (by
    linarith [mul_le_mul_of_nonneg_right hb hh.le, mul_pos ha' hh])
  have hdistance : ‖r+(h:ℂ)*z-r‖ < h/32 := by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
    linarith [mul_lt_mul_of_pos_left hz hh]
  refine ⟨r+(h:ℂ)*z, ?_, hdistance, ?_⟩
  · unfold c at h0
    rw [model_jet, eval_comp, eval_add, eval_mul, eval_X, eval_C, eval_C] at h0
    exact h0
  intro w s hhs hw
  have hsp := hh.trans_le hhs
  constructor
  · have hxw := norm_sub_le_norm_sub_add_norm_sub (r+(h:ℂ)*z) r w
    linarith
  · refine le_trans ?_ (mass_lower a d w r hsp hw)
    change α*s/2 ≤ β*s
    linarith [mul_le_mul_of_nonneg_right hb hsp.le]

end CertifiedRoots.DyadicRecovery
