import CertifiedRoots.DyadicRecovery.Mass

/-!
# From a covered point in a settled square to a slope of the final model

The cases describe a square after selection. They refer only to the
chart before the choice of parameter, the local derivative polynomial,
and the set of blocked indices. In particular neither the value nor
the slope of the final polynomial is a predicate of that decision.
-/

namespace CertifiedRoots.DyadicRecovery

open Finset Polynomial

theorem wide_derivative (v : ℂ[X]) {d u : ℕ} (hd : v.natDegree ≤ d) (hu : d ≤ 16*u)
    (h : ∀ z : ℂ, v.eval z = 0 → 1 ≤ ‖z‖) {w : ℂ} (hw : ‖w‖ ≤ 1/64) :
    (1/2:ℝ)^u * mass d (1/64) v ≤ ‖v.eval w‖ := by
  have hm : (1/2:ℝ)^u ≤ (63/65:ℝ)^d :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by omega : (d+15)/16 ≤ u)).trans (derivative_margin d)
  refine (mul_le_mul_of_nonneg_right hm (mass_nonneg d (by norm_num) v)).trans ?_
  refine mass_bound v hd w (by norm_num) (by norm_num) (by norm_num) ?_
  intro z hz
  have h' := norm_sub_norm_le z w
  rw [norm_sub_rev z w] at h'
  linarith [h z hz]

/-- Admissible evidence from the square covering x. Here V is the
pre-parameter chart, r the grid step and u the global degree loss.
The two mass alternatives refer to the local derivative v, whose
argument w is the coordinate of x in its square. -/
inductive Settled (V : ℂ[X]) (x : ℂ) (u : ℕ) (r : ℝ)
    (i : ℤ) (blocked : Set ℤ) : Prop where
  | outside (h : r/8 < ‖V.eval x + (↑((i:ℝ)*r):ℂ)‖)
  | block (a : ℝ) (h : |a-(V.eval x).re| ≤ r/4)
      (mark : ∀ k : ℤ, ⌊-a/r⌋-2 ≤ k → k ≤ ⌊-a/r⌋+2 → k ∈ blocked)
  | direct (h : (1/2:ℝ)^u*r/128 ≤ ‖(derivative V).eval x‖)
  | ancestor (v : ℂ[X]) (d : ℕ) (w : ℂ)
      (hd : v.natDegree ≤ d) (hu : d ≤ 16*u) (hw : ‖w‖ ≤ 3/8)
      (h : ∀ z : ℂ, v.eval z = 0 → 41/2 ≤ ‖z‖)
      (hm : r/4 ≤ mass d (1/2) v)
      (hs : ‖v.eval w‖ ≤ 4*‖(derivative V).eval x‖)
  | wide (v : ℂ[X]) (d : ℕ) (w : ℂ)
      (hd : v.natDegree ≤ d) (hu : d ≤ 16*u) (hw : ‖w‖ ≤ 1/64)
      (h : ∀ z : ℂ, v.eval z = 0 → 1 ≤ ‖z‖)
      (hm : r ≤ mass d (1/64) v)
      (hs : ‖v.eval w‖ ≤ 128*‖(derivative V).eval x‖)

theorem Settled.margin {V : ℂ[X]} {x : ℂ} {u : ℕ} {r : ℝ}
    {i : ℤ} {blocked : Set ℤ} (hc : Settled V x u r i blocked)
    (hi : i ∉ blocked) (hr : 0 < r)
    (ht : ‖V.eval x + (↑((i:ℝ)*r):ℂ)‖ ≤ r/8) :
    (1/2:ℝ)^u*r/128 ≤ ‖(derivative V).eval x‖ := by
  cases hc with
  | outside h => linarith
  | block a h mark =>
    have hnear : |(V.eval x).re + (i:ℝ)*r| ≤ r/8 := by
      simpa only [Complex.add_re, Complex.ofReal_re] using
        (Complex.abs_re_le_norm _).trans ht
    obtain ⟨hl,hh⟩ := blocked_index hr h hnear
    exact (hi (mark _ hl hh)).elim
  | direct h => exact h
  | ancestor v d w hd hu hw h hm hs =>
    have hbound := ((mul_le_mul_of_nonneg_left hm
      (by positivity : (0:ℝ) ≤ (1/2:ℝ)^u)).trans (ancestor_derivative v hd hu h hw)).trans hs
    linarith [norm_nonneg ((derivative V).eval x)]
  | wide v d w hd hu hw h hm hs =>
    have hbound := ((mul_le_mul_of_nonneg_left hm
      (by positivity : (0:ℝ) ≤ (1/2:ℝ)^u)).trans (wide_derivative v hd hu h hw)).trans hs
    linarith

/-- The chart truncation allowance pays for both the value and slope. -/
lemma choice_budget {j J m T : ℕ} (hj : j ≤ J) (hm : T ≤ m) :
    let ξ := 1/(2:ℝ)^(m+J+20)
    ξ ≤ 1/(2:ℝ)^(j+6) ∧ ξ / (1/(2:ℝ)^(T+6)) ≤ 1/(2:ℝ)^(j+6) := by
  dsimp
  constructor
  · exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  · rw [div_le_iff₀ (by positivity), one_div_mul_one_div, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

/-- V is the model and f the exact chart before setting this
orientation's parameter. The final polynomial p includes both endpoint
choices. The two effect bounds are zero for the second orientation
and follow from later_effect in the first. -/
theorem selected_slope (p f V : ℂ[X]) (x : ℂ)
    {E u J m T : ℕ} {R : ℝ} {i : ℤ} {blocked : Set ℤ}
    (hJ : E+u+9 ≤ J) (hm : T ≤ m)
    (hr : ‖x‖+1/(2:ℝ)^(T+6) ≤ R)
    (hc : Settled V x u (1/(2:ℝ)^E) i blocked) (hi : i ∉ blocked)
    (he : ∀ z : ℂ, ‖z‖ ≤ R → ‖f.eval z - V.eval z‖ ≤ 1/(2:ℝ)^(m+J+20))
    (hv : ‖f.eval x + (↑((i:ℝ)*(1/2^E)):ℂ) - p.eval x‖ ≤ 1/(2:ℝ)^(E+u+9+6))
    (hd : ‖(derivative f).eval x - (derivative p).eval x‖ ≤ 1/(2:ℝ)^(E+u+9+6))
    (hz : p.eval x = 0) :
    1/(2:ℝ)^J < ‖(derivative p).eval x‖ := by
  let r := 1/(2:ℝ)^E
  let t := (↑((i:ℝ)*r):ℂ)
  let γ := 1/(2:ℝ)^(E+u+9+6)
  have hγ : 0 < γ := by unfold γ; positivity
  have hstep : γ ≤ r/64 := by
    unfold γ r
    rw [show 1/(2:ℝ)^E / 64 = 1/((2:ℝ)^E * 64) by ring]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [show (64:ℝ) = 2^6 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨hc₁,hc₂⟩ := choice_budget hJ hm
  have h₁ : ‖f.eval x - V.eval x‖ ≤ γ :=
    (he _ (by linarith [show 0 < 1/(2:ℝ)^(T+6) by positivity])).trans hc₁
  have h₂ := chart_derivative f V x (by positivity) hr he
  have h₃ := (le_abs_self _).trans (h₂.trans hc₂)
  rw [hz, sub_zero] at hv
  have hnear : ‖V.eval x + t‖ ≤ r/8 := by
    rw [show V.eval x+t = f.eval x+t - (f.eval x-V.eval x) by ring]
    refine (norm_sub_le ..).trans ?_
    change ‖f.eval x+t‖ ≤ γ at hv
    linarith
  have h₄ := hc.margin hi (by positivity) hnear
  have hx : (1/2:ℝ)^u*(1/(2:ℝ)^E)/128 = 256*γ := by
    unfold γ
    rw [div_pow, one_pow]
    simp only [pow_add]
    field_simp
    ring
  rw [hx] at h₄
  have h₅ := (norm_sub_norm_le _ _).trans hd
  refine lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hJ)) ?_
  rw [show 1/(2:ℝ)^(E+u+9) = 64*γ by
    unfold γ; rw [pow_add _ (E+u+9) 6]; field_simp; ring]
  unfold γ at *
  linarith

end CertifiedRoots.DyadicRecovery
