import CertifiedRoots.DyadicRecovery.Disk

/-!
# From the Taylor estimates to the final implemented decision

Here `c` is the exact chart model at one cell, `v` is its stored dyadic
approximation and `p` is the actual perturbed polynomial in chart
coordinates. The two errors are a function approximation on the
circle and a coefficient error in the sum of component magnitudes.
-/

namespace CertifiedRoots.DyadicRecovery

open Polynomial Finset

noncomputable def components (z : ℂ) : ℝ := |z.re| + |z.im|

lemma components_nonneg (z : ℂ) : 0 ≤ components z := by
  unfold components
  positivity

lemma components_bound (z : ℂ) : components z ≤ 3/2 * ‖z‖ := by
  have h : components z ^ 2 ≤ 2 * ‖z‖^2 := by
    unfold components
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_abs z.re, sq_abs z.im, sq_nonneg (|z.re| - |z.im|)]
  nlinarith [norm_nonneg z, sq_nonneg ‖z‖]

lemma components_difference (v c : ℂ) :
    components v ≤ (3/2)*‖c‖ + components (v-c) := by
  have ht := components_bound c
  unfold components at *
  rw [Complex.sub_re, Complex.sub_im]
  have h (a b : ℝ) : |a| ≤ |b| + |a-b| := by
    simpa using abs_add_le b (a-b)
  linarith [h v.re c.re, h v.im c.im]

lemma components_peak (z : ℂ) : (2/3)*‖z‖ ≤ max |z.re| |z.im| := by
  have ha : Real.sqrt 2 ≤ 3/2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hb := Complex.norm_le_sqrt_two_mul_max z
  have hc : 0 ≤ max |z.re| |z.im| := (abs_nonneg _).trans (le_max_left _ _)
  linarith [mul_le_mul_of_nonneg_right ha hc]

lemma component_circle {k : ℕ} {c v : ℕ → ℂ} {ξ : ℝ}
    (h : ∑ j ∈ range k, components (v j-c j) ≤ ξ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(∑ j ∈ range k, c j*z^j) - ∑ j ∈ range k, v j*z^j‖ ≤ ξ := by
  rw [norm_sub_rev, ← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) h)
  rw [← sub_mul, norm_mul, norm_pow, hz, one_pow, mul_one]
  exact Complex.norm_le_abs_re_add_abs_im _

/-- From explicit exponents and the analytic chart estimates, deduce
that the last cell certifies exactly one simple true root. No strict
dominance or nonvanishing on the contour is assumed. -/
theorem budgeted_disk (p : ℂ[X]) (origin scale : ℂ) (hs : scale ≠ 0)
    {m J C T : ℕ} {α : ℝ} (hm : J+C+24 ≤ m) (ht : T+6 ≤ m)
    (ha : 1/(2:ℝ)^J ≤ α) (c v : ℕ → ℂ) {k : ℕ} (hk : 1 < k) :
    let h := 1/(2:ℝ)^m
    let ξ := 1/(2:ℝ)^(m+J+20)
    let Q := 2^C*h^2
    (∀ z : ℂ, ‖z‖ = 1 →
      ‖p.eval (origin+scale*z) - ∑ j ∈ range k, c j*z^j‖ ≤ ξ) →
    (∑ j ∈ range k, components (v j-c j) ≤ ξ) →
    (‖c 0‖ ≤ 3*α*h/8+Q+ξ) →
    (h*(α-2^C*h-2^(T+6)*ξ) ≤ ‖c 1‖) →
    (∑ j ∈ ((range k).erase 1).erase 0, ‖c j‖) ≤ 8*Q →
    (∑ j ∈ (range k).erase 1, components (v j)) + ξ + ξ + α*h/10 <
      max |(v 1).re| |(v 1).im| ∧
    ∃ a : ℂ, ‖a-origin‖ < ‖scale‖ ∧ p.eval a = 0 ∧ (derivative p).eval a ≠ 0 ∧
      ∀ w : ℂ, ‖w-origin‖ ≤ ‖scale‖ → p.eval w = 0 → w = a := by
  intro h ξ Q happ htr hzero hone htail
  obtain ⟨hq,hx,hd⟩ := linear_slack hm ht ha
  have hα : 0 < α := lt_of_lt_of_le (by positivity) ha
  have hh : 0 < h := by unfold h; positivity
  have hb : 0 ≤ ξ := by unfold ξ; positivity
  have hl : ‖v 1-c 1‖ ≤ ξ := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    exact (Finset.single_le_sum (f := fun j => components (v j-c j))
      (fun i _ => components_nonneg _) (Finset.mem_range.mpr hk)).trans htr
  have hslope : 2/3*(α*h-Q-2^(T+6)*h*ξ)-ξ ≤ max |(v 1).re| |(v 1).im| := by
    have hsrc := norm_sub_le (v 1) (v 1-c 1)
    rw [sub_sub_cancel] at hsrc
    unfold Q
    linarith [components_peak (v 1)]
  let S := (range k).erase 1
  have hrest : ∑ j ∈ S, components (v j) ≤ 3/2*(3*(α*h)/8+Q+ξ+8*Q)+ξ := by
    have hsum : (∑ j ∈ S, components (v j-c j)) ≤ ξ := by
      exact (Finset.sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        fun _ _ _ => components_nonneg _).trans htr
    have hsum' : ∑ j ∈ S, ‖c j‖ ≤ 3*(α*h)/8+Q+ξ+8*Q := by
      have hz : 0 ∈ S := by simp [S]; omega
      rw [← Finset.sum_erase_add _ _ hz]
      dsimp [S]
      linarith
    calc
      _ ≤ ∑ j ∈ S, (3/2*‖c j‖ + components (v j-c j)) :=
          Finset.sum_le_sum fun j _ => components_difference _ _
      _ ≤ _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
  refine ⟨final_linear (mul_pos hα hh) hq hx hd le_rfl hslope hrest, ?_⟩
  apply terminal_disk p origin scale hs v hk (mul_pos hα hh) hq hx hd le_rfl hslope hrest
  intro z hz
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∑ j ∈ range k, c j*z^j) _).trans
    (add_le_add (happ z hz) (component_circle htr hz))

end CertifiedRoots.DyadicRecovery
