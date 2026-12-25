import CertifiedRoots.DyadicRecovery.Exclusion
import CertifiedRoots.DyadicRecovery.Slope

/-!
# Error accounting for the numerical screen in multiscale selection

Radii here are in the coordinates of the Taylor series at the
current square. A value may have lost coefficients, including some
at the high end of a derivative. Those zeros must still be charged
in the error hypothesis on the complete row.
-/

namespace CertifiedRoots.DyadicRecovery.Screen

open Finset Polynomial

noncomputable section

variable {d : ℕ} {s b e a : ℝ} {z : ℂ} {p : ℂ[X]} {v : ℕ → ℂ}

def sumAt (d : ℕ) (s : ℝ) (v : ℕ → ℂ) : ℝ :=
  ∑ j ∈ range (d+1), components (v j) * s^j

/-- Record a row whose coefficient sums were rounded down. The
bound a may count only the stored entries if the rest are zero. -/
structure Row (p : ℂ[X]) (d : ℕ) (v : ℕ → ℂ) (s b e a : ℝ) : Prop where
  deg : p.natDegree ≤ d
  radius : 0 ≤ s ∧ s ≤ 1
  err : weight (fun j => v j - p.coeff j) d ≤ e
  lower : b ≤ sumAt d s v
  upper : sumAt d s v ≤ b+a

lemma down {k : ℕ} {c : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) :
    let b := ∑ j ∈ range k, (⌊c j / δ⌋ : ℝ)*δ
    b ≤ ∑ j ∈ range k, c j ∧ ∑ j ∈ range k, c j ≤ b+k*δ := by
  dsimp
  constructor
  · exact sum_le_sum fun j _ => (le_div_iff₀ hδ).mp (Int.floor_le _)
  · have hc : (∑ _ ∈ range k, δ) = k*δ := by simp
    rw [← hc,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have h := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (c j / δ))
    linarith

lemma Row.bounds (h : Row p d v s b e a) :
    b ≤ 3/2*mass d s p+e ∧ mass d s p ≤ b+a+e := by
  have hs := h.radius.1
  have he (i : ℕ) : components (v i-p.coeff i) * s^i ≤ components (v i-p.coeff i) :=
    mul_le_of_le_one_right (components_nonneg _) (pow_le_one₀ hs h.radius.2)
  constructor
  · refine h.lower.trans (le_trans ?_ (add_le_add (le_refl _) h.err))
    unfold sumAt mass weight
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have h₁ := mul_le_mul_of_nonneg_right (components_difference (v i) (p.coeff i))
      (pow_nonneg hs i)
    linarith only [h₁, he i]
  · refine le_trans ?_ (add_le_add h.upper h.err)
    unfold mass sumAt weight
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have h₀ := norm_sub_le (v i) (v i-p.coeff i)
    rw [sub_sub_cancel] at h₀
    have h₁ : ‖p.coeff i‖ ≤ components (v i)+components (v i-p.coeff i) :=
      h₀.trans (add_le_add (Complex.norm_le_abs_re_add_abs_im _)
        (Complex.norm_le_abs_re_add_abs_im _))
    linarith only [mul_le_mul_of_nonneg_right h₁ (pow_nonneg hs i),he i]

/-- Lower certificate at any point in the test disk from the
component peak of the stored constant and a rounded sum. -/
lemma Row.direct (h : Row p d v s b e a) (hz : ‖z‖ ≤ s) :
    max |(v 0).re| |(v 0).im| - (b-components (v 0)+a+e) ≤ ‖p.eval z‖ := by
  have h₀ : 0 ∈ range (d+1) := by simp
  have hv : ‖(model v d).eval z - v 0‖ ≤ sumAt d s v - components (v 0) := by
    unfold sumAt
    rw [eval_model, ← Finset.sum_erase_add _ _ h₀, ← Finset.sum_erase_add _ _ h₀,
      pow_zero,pow_zero,mul_one,mul_one,add_sub_cancel_right,add_sub_cancel_right]
    refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul,norm_pow]
    exact mul_le_mul (Complex.norm_le_abs_re_add_abs_im _)
      (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (components_nonneg _)
  have hm : max |(v 0).re| |(v 0).im| ≤ ‖v 0‖ :=
    max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
  have hu := norm_sub_le ((model v d).eval z) ((model v d).eval z - v 0)
  rw [sub_sub_cancel] at hu
  have ht := (norm_sub_norm_le _ _).trans
    ((eval_discrepancy v p h.deg (hz.trans h.radius.2)).trans h.err)
  linarith only [hv,hm,hu,ht,h.upper]

lemma variation (hd : p.natDegree ≤ d+1) (hz : ‖z‖ ≤ s) :
    ‖p.eval z - p.coeff 0‖ ≤ s*mass d s (derivative p) := by
  have hs := (norm_nonneg _).trans hz
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd),sum_range_succ',pow_zero,
    mul_one,add_sub_cancel_right,mass,mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun j _ => ?_)
  have hm : ‖p.coeff (j+1)‖ ≤ ‖(derivative p).coeff j‖ := by
    rw [coeff_derivative,norm_mul,← Nat.cast_succ,Complex.norm_natCast]
    exact le_mul_of_one_le_right (norm_nonneg _) (by simp)
  rw [norm_mul,norm_pow,mul_left_comm s,← pow_succ']
  exact mul_le_mul hm (pow_le_pow_left₀ (norm_nonneg _) hz _)
    (by positivity) (norm_nonneg _)

lemma Row.motion (h : Row (derivative p) d v s b e a) (hp : p.natDegree ≤ d+1)
    (hz : ‖z‖ ≤ s) {u : ℂ} (hc : ‖p.coeff 0-u‖ ≤ e) :
    ‖p.eval z-u‖ ≤ s*(b+a+e)+e := by
  exact (norm_sub_le_norm_sub_add_norm_sub (p.eval z) (p.coeff 0) u).trans
    (add_le_add ((variation hp hz).trans
      (mul_le_mul_of_nonneg_left h.bounds.2 h.radius.1)) hc)

end
end CertifiedRoots.DyadicRecovery.Screen
