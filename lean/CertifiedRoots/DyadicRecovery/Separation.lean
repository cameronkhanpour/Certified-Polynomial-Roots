import CertifiedRoots.DyadicRecovery.Taylor

/-!
# Relative separation of the roots selected by the two endpoint searches

The derivative margin is required only at the root in the oriented
unit disk. No conditioning estimate is assumed for the other point.
The proof works directly on polynomial coefficients. Reversing both
points preserves the relative separation with the larger denominator.
-/

namespace CertifiedRoots.DyadicRecovery
open Finset Polynomial

private lemma short_difference (w z : ℂ) (hw : ‖w‖ ≤ 1) {i : ℕ}
    (h : (i:ℝ)*‖z-w‖ ≤ 1/2) :
    ‖z^i-w^i‖ ≤ 2*i*‖z-w‖ := by
  induction i with
  | zero => simp
  | succ j ih =>
    have h' : (j:ℝ)*‖z-w‖ ≤ 1/2 := by push_cast at h; nlinarith [norm_nonneg (z-w)]
    have hm : ‖z^j‖ ≤ 2 := by
      have hf := finite_product j (norm_nonneg (z-w))
      have hl := mul_le_mul_of_nonneg_right
        (show 1/2 ≤ 1-j*‖z-w‖ by linarith) (show 0 ≤ (1+‖z-w‖)^j by positivity)
      rw [norm_pow]
      refine (pow_le_pow_left₀ (norm_nonneg _) ?_ j).trans (by linarith : (1+‖z-w‖)^j ≤ 2)
      have ha := norm_sub_norm_le z w
      linarith
    rw [show z^(j+1)-w^(j+1) = w*(z^j-w^j)+z^j*(z-w) by
      rw [pow_succ, pow_succ]; ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, norm_mul]
    push_cast
    exact (add_le_add (mul_le_mul hw (ih h') (norm_nonneg _) (by norm_num))
      (mul_le_mul_of_nonneg_right hm (norm_nonneg _))).trans_eq (by ring)

lemma short_remainder (w z : ℂ) (hw : ‖w‖ ≤ 1) {i : ℕ}
    (h : (i:ℝ)*‖z-w‖ ≤ 1/2) :
    ‖z^i-w^i-(i:ℂ)*w^(i-1)*(z-w)‖ ≤ (i:ℝ)^2 * ‖z-w‖^2 := by
  induction i with
  | zero => simp
  | succ j ih =>
    have h' : (j:ℝ)*‖z-w‖ ≤ 1/2 := by push_cast at h; nlinarith [norm_nonneg (z-w)]
    have ha : w*((j:ℂ)*w^(j-1)) = (j:ℂ)*w^j := by
      cases j with
      | zero => simp
      | succ k => rw [Nat.add_sub_cancel, pow_succ w k]; ring
    rw [show z^(j+1)-w^(j+1)-((j+1:ℕ):ℂ)*w^(j+1-1)*(z-w) =
        w*(z^j-w^j-(j:ℂ)*w^(j-1)*(z-w)) + (z^j-w^j)*(z-w) by
      rw [mul_sub w, ← mul_assoc w ((j:ℂ)*_), ha, Nat.add_sub_cancel,
        pow_succ z j, pow_succ w j]; push_cast; ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, norm_mul]
    push_cast
    refine (add_le_add (mul_le_mul hw (ih h') (norm_nonneg _) (by norm_num))
      (mul_le_mul_of_nonneg_right (short_difference w z hw h') (norm_nonneg _))).trans ?_
    nlinarith [sq_nonneg ‖z-w‖]

/-- Taylor remainder in a neighborhood of the closed unit disk. -/
theorem unit_remainder (a : ℕ → ℂ) (n : ℕ) (w z : ℂ) (hw : ‖w‖ ≤ 1)
    (h : (n:ℝ)*‖z-w‖ ≤ 1/2) :
    ‖(model a n).eval z - (model a n).eval w -
      (derivative (model a n)).eval w * (z-w)‖ ≤
      (∑ j ∈ range (n+1), ‖a j‖) * (n:ℝ)^2 * ‖z-w‖^2 := by
  have he : (derivative (model a n)).eval w =
      ∑ j ∈ range (n+1), a j * (j:ℂ) * w^(j-1) := by
    simp only [model, map_sum, eval_finsetSum, derivative_C_mul_X_pow, eval_mul,
      eval_C, eval_pow, eval_X]
  rw [he, eval_model, eval_model, Finset.sum_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j hj => ?_)
  have hj' : (j:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
  have h' := (mul_le_mul_of_nonneg_right hj' (norm_nonneg (z-w))).trans h
  rw [show a j*z^j - a j*w^j - a j*(j:ℂ)*w^(j-1)*(z-w) =
    a j*(z^j-w^j-(j:ℂ)*w^(j-1)*(z-w)) by ring, norm_mul, mul_assoc ‖a j‖]
  refine mul_le_mul_of_nonneg_left ((short_remainder w z hw h').trans ?_) (norm_nonneg _)
  gcongr

/-- A margin at w alone suffices to preclude a second root. -/
theorem oriented_separation (a : ℕ → ℂ) {n J D : ℕ} (w z : ℂ) (hw : ‖w‖ ≤ 1)
    (hn : (n:ℝ) ≤ 2^D)
    (ha : (∑ j ∈ range (n+1), ‖a j‖)*(n:ℝ)^2 ≤ 2^D)
    (hα : 1/(2:ℝ)^J ≤ ‖(derivative (model a n)).eval w‖)
    (hw0 : (model a n).eval w = 0) (hz0 : (model a n).eval z = 0) (hne : z ≠ w) :
    1/(2:ℝ)^(J+D+3) * max ‖z‖ ‖w‖ < ‖z-w‖ := by
  have hp : 0 < ‖z-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hj : (1:ℝ) ≤ 2^J := one_le_pow₀ (by norm_num)
  have hd : (1:ℝ) ≤ 2^D := one_le_pow₀ (by norm_num)
  have hb : 1/(2:ℝ)^(J+D+2) < ‖z-w‖ := by
    by_contra! h
    have hsmall : (2:ℝ)^D * ‖z-w‖ ≤ (1/2^J)/4 := by
      refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^D)).trans_eq ?_
      rw [pow_add, pow_add]; field_simp; ring
    have hstep : (n:ℝ)*‖z-w‖ ≤ 1/2 := by
      have ht := (mul_le_mul_of_nonneg_right hn hp.le).trans hsmall
      linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hj]
    have ht := unit_remainder a n w z hw hstep
    rw [hw0, hz0, sub_self, zero_sub, norm_neg, norm_mul] at ht
    have hf := (mul_le_mul_of_nonneg_right hα hp.le).trans
      (ht.trans (mul_le_mul_of_nonneg_right ha (sq_nonneg _)))
    rw [sq, ← mul_assoc] at hf
    have hg := le_of_mul_le_mul_right hf hp
    linarith [show (0:ℝ) < 1/2^J by positivity]
  rcases le_or_gt (max ‖z‖ ‖w‖) 2 with hm|hm
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm (by positivity)) ?_
    rw [show 1/(2:ℝ)^(J+D+3)*2=1/(2:ℝ)^(J+D+2) by
      rw [show J+D+3=J+D+2+1 by omega, pow_succ]; field_simp]
    exact hb
  · have hzw : ‖w‖ ≤ ‖z‖ := by rcases max_choice ‖z‖ ‖w‖ with h|h <;> linarith
    rw [max_eq_left hzw] at hm ⊢
    have hx : 1/(2:ℝ)^(J+D+3) ≤ 1/2 :=
      one_div_le_one_div_of_le (by norm_num)
        (by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
              (by omega : 1 ≤ J+D+3)))
    exact (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans_lt
      (by linarith [norm_sub_norm_le z w])

/-- Relative separation is unchanged by taking both reciprocals. -/
theorem separation_reciprocal {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (c : ℝ) :
    c * max ‖z⁻¹‖ ‖w⁻¹‖ < ‖z⁻¹-w⁻¹‖ ↔ c * max ‖z‖ ‖w‖ < ‖z-w‖ := by
  have hp := mul_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hw)
  rw [← mul_lt_mul_iff_left₀ hp]
  have h : (z⁻¹-w⁻¹)*(z*w) = w-z := by field_simp
  have he : ‖z⁻¹-w⁻¹‖ * (‖z‖ * ‖w‖) = ‖z-w‖ := by
    rw [← norm_mul z w, ← norm_mul, h, norm_sub_rev]
  rw [he, mul_assoc, max_mul_of_nonneg _ _ hp.le, norm_inv, norm_inv,
      ← mul_assoc, inv_mul_cancel₀ (norm_pos_iff.mpr hz).ne', one_mul,
      mul_comm ‖z‖ ‖w‖, ← mul_assoc, inv_mul_cancel₀ (norm_pos_iff.mpr hw).ne',
      one_mul, max_comm]

end CertifiedRoots.DyadicRecovery
