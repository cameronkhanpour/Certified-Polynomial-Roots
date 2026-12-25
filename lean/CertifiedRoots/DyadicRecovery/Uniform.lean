import CertifiedRoots.DyadicRecovery.Taylor
import Mathlib.Analysis.Complex.Liouville

/-!
# From a single chart approximation to a certified disk

Here p is the normalized exact polynomial in chart coordinates. Its
approximation P need only be bounded in value on the chart. The slope
estimate follows from Cauchy's inequality on a small circle.
-/

namespace CertifiedRoots.DyadicRecovery

open Finset Polynomial Metric

/-- Obtain a derivative error bound from uniform value error. -/
lemma chart_derivative (p q : ℂ[X]) (r : ℂ) {R ξ s : ℝ} (hs : 0 < s)
    (hr : ‖r‖ + s ≤ R) (he : ∀ z : ℂ, ‖z‖ ≤ R → ‖p.eval z - q.eval z‖ ≤ ξ) :
    |‖(derivative q).eval r‖ - ‖(derivative p).eval r‖| ≤ ξ/s := by
  let f := fun z => p.eval z - q.eval z
  have hf : Differentiable ℂ f := p.differentiable.sub q.differentiable
  have hd : deriv f r = (derivative p).eval r - (derivative q).eval r :=
    ((p.hasDerivAt r).sub (q.hasDerivAt r)).deriv
  rw [abs_sub_comm]
  refine (abs_norm_sub_norm_le ..).trans ?_
  rw [← hd]
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hs hf.diffContOnCl ?_
  intro z hz
  have h : ‖z-r‖ = s := by simpa only [mem_sphere, dist_eq_norm] using hz
  apply he
  have ht := norm_add_le (z-r) r
  rw [sub_add_cancel] at ht
  linarith

lemma at_scale {h : ℝ} (hh : 0 < h) (r w : ℂ) :
    w + (h:ℂ)*((r-w)/h) = r := by
  rw [mul_div_cancel₀ _ (by exact_mod_cast hh.ne')]
  ring

/-- The last square certifies the very root it covers. The margin
αh/10 is additional to the two error allowances used by the actual test.
The hypotheses outside the size and geometric conditions are the uniform
approximation, the floor on the true slope, and the translation error. -/
theorem uniform_disk (p : ℂ[X]) (a v : ℕ → ℂ) (w r : ℂ)
    {d m J D T : ℕ} {R : ℝ} (h1 : 0 < d) (hd : d ≤ 2^T)
    (hm : J+D+30 ≤ m) (ht : T+6 ≤ D)
    (hmass : (∑ i ∈ range (d+1), ‖a i‖)*((2:ℝ)^T)^2 ≤ 2^D)
    (hr : p.eval r = 0) (hu : ‖r‖ ≤ 1) (hdomain : ‖r‖+1/(2:ℝ)^(T+6) ≤ R)
    (ha : 1/(2:ℝ)^J ≤ ‖(derivative p).eval r‖) :
    let h := 1/(2:ℝ)^m
    let ξ := 1/(2:ℝ)^(m+J+20)
    ‖r-w‖ ≤ 3*h/8 →
    (∀ z : ℂ, ‖z‖ ≤ R → ‖p.eval z - (model a d).eval z‖ ≤ ξ) →
    (∑ j ∈ range (d+1), components (v j - jet a d w h j) ≤ ξ) →
    (∑ j ∈ (range (d+1)).erase 1, components (v j)) + ξ + ξ +
      ‖(derivative p).eval r‖*h/10 < max |(v 1).re| |(v 1).im| ∧
    ‖r-w‖ < h ∧ (derivative p).eval r ≠ 0 ∧
    ∀ y : ℂ, ‖y-w‖ ≤ h → p.eval y = 0 → y = r := by
  intro h ξ hw he htr
  have hh : 0 < h := by unfold h; positivity
  have hh' : ‖(h:ℂ)‖ = h := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  have hs : 0 < 1/(2:ℝ)^(T+6) := by positivity
  have h2 : 2*h ≤ 1/(2:ℝ)^(T+6) := by
    have hb : (2:ℝ)^(T+6+1) ≤ 2^m := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at hb
    unfold h
    field_simp
    linarith
  have hcenter : ‖w‖ ≤ ‖r‖+3*h/8 := by
    have hb := norm_sub_le r (r-w)
    rw [sub_sub_cancel] at hb
    linarith
  have hh0 : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hzu : ‖(r-w)/(h:ℂ)‖ ≤ 3/8 := by rw [norm_div, hh', div_le_iff₀ hh]; linarith
  have hz : ‖(model a d).eval (w+(h:ℂ)*((r-w)/h))‖ ≤ ξ := by
    rw [at_scale hh]
    have e := he r (by linarith)
    simpa [hr] using e
  have hsl : |‖(derivative (model a d)).eval (w+(h:ℂ)*((r-w)/h))‖ -
              ‖(derivative p).eval r‖| ≤ 2^(T+6)*ξ := by
    rw [at_scale hh]
    simpa only [div_div_eq_mul_div, div_one, mul_comm ξ] using
      chart_derivative p (model a d) r hs hdomain he
  have hcircle (z : ℂ) (hz' : ‖z‖ = 1) :
      ‖p.eval (w+(h:ℂ)*z) - (model a d).eval (w+(h:ℂ)*z)‖ ≤ ξ := by
    apply he
    have hle := norm_add_le w ((h:ℂ)*z)
    rw [norm_mul, hh', hz', mul_one] at hle
    linarith
  obtain ⟨hdecision,y,hy,hy0,hyd,honly⟩ :=
    covered_disk p w (h:ℂ) hh0 a v w ((r-w)/h) h1 hd hm ht ha hzu hmass (by linarith)
      hz hsl hcircle htr
  have heq := honly r (by rw [hh']; linarith) hr
  rw [← heq] at hyd honly
  exact ⟨hdecision, by linarith, hyd, fun z hz' => honly z (by rwa [hh'])⟩

end CertifiedRoots.DyadicRecovery
