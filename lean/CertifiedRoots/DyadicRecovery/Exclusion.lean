import CertifiedRoots.DyadicRecovery.Uniform

/-!
# Soundness of a positive root exclusion test

The polynomial in the first row is normalized by a nonzero scalar.
Work at a hypothetical zero and square its argument at each step.
Only one factor needs an error estimate. The other is bounded by the
full stored mass, so the implementation's coefficient error recurrence
has more than enough allowance for soundness.
-/

namespace CertifiedRoots.DyadicRecovery

open Finset Polynomial

noncomputable def weight (v : ℕ → ℂ) (d : ℕ) : ℝ :=
  ∑ j ∈ range (d+1), components (v j)

lemma weight_nonneg (v : ℕ → ℂ) (d : ℕ) : 0 ≤ weight v d :=
  Finset.sum_nonneg fun _ _ => components_nonneg _

lemma eval_weight (v : ℕ → ℂ) (d : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(model v d).eval z‖ ≤ weight v d := by
  rw [eval_model]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans
    (Complex.norm_le_abs_re_add_abs_im _)

lemma eval_discrepancy (v : ℕ → ℂ) {d : ℕ} (p : ℂ[X]) (hp : p.natDegree ≤ d)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(model v d).eval z - p.eval z‖ ≤ weight (fun j => v j - p.coeff j) d := by
  rw [eval_model, eval_eq_sum_range' (Nat.lt_succ_iff.mpr hp), ← Finset.sum_sub_distrib]
  simpa only [eval_model, sub_mul] using eval_weight (fun j => v j - p.coeff j) d hz

lemma no_zero (v : ℕ → ℂ) (d : ℕ) {E : ℝ}
    (h : weight v d - components (v 0) + E < max |(v 0).re| |(v 0).im|)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : E < ‖(model v d).eval z‖ := by
  have h0 : 0 ∈ range (d+1) := by simp
  have hrest : ‖(model v d).eval z - v 0‖ ≤ weight v d - components (v 0) := by
    unfold weight
    rw [eval_model, ← Finset.sum_erase_add _ _ h0, ← Finset.sum_erase_add _ _ h0,
      pow_zero, mul_one, add_sub_cancel_right, add_sub_cancel_right]
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans
      (Complex.norm_le_abs_re_add_abs_im _)
  have hpeak : max |(v 0).re| |(v 0).im| ≤ ‖v 0‖ :=
    max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
  have ht := norm_sub_le ((model v d).eval z) ((model v d).eval z - v 0)
  rw [sub_sub_cancel] at ht
  linarith

lemma even_odd_square (p e o : ℂ[X])
    (h : ∀ z : ℂ, p.eval z = e.eval (z^2) + z*o.eval (z^2)) (z : ℂ) :
    (e^2-X*o^2).eval (z^2) = p.eval z * p.eval (-z) := by
  rw [eval_sub, eval_mul, eval_X, eval_pow, eval_pow, h, h, neg_sq]
  ring

/-- A translated polynomial with small constant component error
cannot acquire a false zero exclusion through rounded Graeffe steps.
All coefficient bounds are on finite vectors with absent terms padded
by zero. The inequality on E includes rounding the next bound up. -/
theorem graeffe_sound (p : ℂ[X]) (d k : ℕ) (hp : p.natDegree ≤ d)
    (v : ℕ → ℕ → ℂ) (g : ℕ → ℂ[X]) (E δ : ℕ → ℝ)
    (h0 : weight (fun j => v 0 j - p.coeff j) d ≤ E 0)
    (hdeg : ∀ i < k, (g i).natDegree ≤ d)
    (hprod : ∀ i < k, ∀ z : ℂ, (g i).eval (z^2) =
      (model (v i) d).eval z * (model (v i) d).eval (-z))
    (hround : ∀ i < k, weight (fun j => v (i+1) j - (g i).coeff j) d ≤ δ i)
    (hnext : ∀ i < k, (2*weight (v i) d+E i)*E i + δ i ≤ E (i+1))
    (haccept : weight (v k) d - components (v k 0) + E k <
        max |(v k 0).re| |(v k 0).im|) :
    ∀ z : ℂ, ‖z‖ ≤ 1 → p.eval z ≠ 0 := by
  intro z hz hr
  have h : ∀ i ≤ k, ∃ w : ℂ, ‖w‖ ≤ 1 ∧ ‖(model (v i) d).eval w‖ ≤ E i := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨z,hz,?_⟩
      simpa [hr] using (eval_discrepancy (v 0) p hp hz).trans h0
    | succ i ih =>
      have hi' : i < k := hi
      obtain ⟨w,hw,hv⟩ := ih (by omega)
      have hs : ‖w^2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw
      have hn := eval_weight (v i) d (by simpa using hw : ‖-w‖ ≤ 1)
      have he : 0 ≤ E i := (norm_nonneg _).trans hv
      have ha := weight_nonneg (v i) d
      have hp' : ‖(g i).eval (w^2)‖ ≤ (2*weight (v i) d+E i)*E i := by
        rw [hprod i hi', norm_mul, mul_comm]
        exact mul_le_mul (by linarith) hv (norm_nonneg _) (by positivity)
      have hd := (eval_discrepancy (v (i+1)) (g i) (hdeg i hi') hs).trans (hround i hi')
      refine ⟨w^2,hs,?_⟩
      have ht := norm_sub_le ((g i).eval (w^2)) ((g i).eval (w^2) - (model (v (i+1)) d).eval (w^2))
      rw [sub_sub_cancel, norm_sub_rev] at ht
      linarith [hnext i hi']
  obtain ⟨w,hw,hv⟩ := h k le_rfl
  exact (no_zero (v k) d haccept hw).not_ge hv

end CertifiedRoots.DyadicRecovery
