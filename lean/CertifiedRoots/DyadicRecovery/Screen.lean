import CertifiedRoots.DyadicRecovery.Variation
import CertifiedRoots.DyadicRecovery.Trace

/-!
# From multiscale comparisons to a selection leaf

The local derivative row is in Taylor coordinates on a disk of
radius R = 128 times the square's half side. Test the box, blocking,
constant derivative and derivative exclusion alternatives against
the whole square, before asking whether the root belongs to it.
-/

namespace CertifiedRoots.DyadicRecovery.Screen

open Finset Polynomial Trace

noncomputable section

variable {d u : ℕ} {s b e a r lo hi R : ℝ} {i : ℤ} {blocked : Set ℤ}
    {p V : ℂ[X]} {v : ℕ → ℂ} {z c y : ℂ}

def shifted (V : ℂ[X]) (c : ℂ) (R : ℝ) :=
  V.comp (C c + C (R:ℂ)*X)

/-- Decision on a retained square. In a clipped grid, positions
outside the grid may equivalently be included in blocked. -/
inductive Decision (p : ℂ[X]) (v : ℕ → ℂ) (y : ℂ) (b e a r lo hi : ℝ)
    (u : ℕ) (blocked : Set ℤ) : Prop where
  | outside (margin : ℝ) (round : (b+a+e)/64 + e + r/8 ≤ margin)
      (test : margin < |y.im| ∨ margin < y.re+lo ∨ y.re+hi < -margin)
  | block (x : ℝ) (variation : b ≤ 2*r) (coarse : |x-y.re| ≤ r/64)
      (marks : ∀ k : ℤ, ⌊-x/r⌋-2 ≤ k → k ≤ ⌊-x/r⌋+2 → k ∈ blocked)
  | direct (test : b - components (v 0) + a + e + (1/2:ℝ)^u*r <
      max |(v 0).re| |(v 0).im|)
  | wide (large : 2*r < b) (clear : ∀ w : ℂ, (derivative p).eval w = 0 → 1 ≤ ‖w‖)

lemma avoid {M : ℝ} {w y : ℂ} (hr : lo ≤ (i:ℝ)*r ∧ (i:ℝ)*r ≤ hi)
    (hm : ‖w-y‖ + r/8 ≤ M)
    (hout : M < |y.im| ∨ M < y.re+lo ∨ y.re+hi < -M) :
    r/8 < ‖w + (↑((i:ℝ)*r):ℂ)‖ := by
  by_contra! h
  have hx := abs_le.mp ((Complex.abs_re_le_norm _).trans h)
  have hy := abs_le.mp ((Complex.abs_im_le_norm _).trans h)
  have hv := abs_le.mp (Complex.abs_re_le_norm (w-y))
  have hu := abs_le.mp (Complex.abs_im_le_norm (w-y))
  simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,add_zero] at hx hy hv hu
  rcases hout with h₁|h₁|h₁
  · exact (not_le.mpr h₁) (abs_le.mpr ⟨by linarith,by linarith⟩)
  · linarith
  · linarith

theorem sound (hp : p = shifted V c R) (hd : p.natDegree ≤ d+1)
    (hu : d ≤ 16*u) (hR : 0 < R) (hR' : R ≤ 128)
    (hrow : Row (derivative p) d v (1/64) b e a)
    (hc : ‖p.coeff 0-y‖ ≤ e)
    (herr : a+e ≤ (mass d (1/64) (derivative p)+r)/128) (ha : 0 ≤ a) (hr : 0 < r)
    (hi' : lo ≤ (i:ℝ)*r ∧ (i:ℝ)*r ≤ hi)
    (h : Decision p v y b e a r lo hi u blocked)
    (hz : ‖z‖ ≤ 1/64) : Settled V (c+R*z) u r i blocked := by
  have hv : p.eval z = V.eval (c+R*z) := by
    rw [hp,shifted,eval_comp,eval_add,eval_mul,eval_C,eval_C,eval_X]
  have ht : ‖(derivative p).eval z‖ ≤ 128 * ‖(derivative V).eval (c+R*z)‖ := by
    have h₁ : (derivative p).eval z = (derivative V).eval (c+R*z)*R := by
      rw [hp,shifted,derivative_comp,eval_mul,eval_comp]
      simp
      exact mul_comm _ _
    rw [h₁,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,mul_comm]
    exact mul_le_mul_of_nonneg_right hR' (norm_nonneg _)
  have hm := hrow.motion hd hz hc
  have he := hrow.bounds.2
  rw [hv] at hm
  cases h with
  | outside margin hround test =>
    exact .outside (avoid hi' (by linarith) test)
  | block x hvar hcoarse hmarks =>
    refine .block x ?_ hmarks
    have hw := abs_le.mp ((Complex.abs_re_le_norm _).trans hm)
    rw [Complex.sub_re] at hw
    obtain ⟨h₀,h₁⟩ := abs_le.mp hcoarse
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  | direct test =>
    have h₁ := hrow.direct hz
    exact .direct (by linarith)
  | wide hlarge hclear =>
    exact .wide _ d z hrow.deg hu hz hclear (by linarith [hrow.bounds.1]) ht

/-- A successful comparison at any level is sufficient for the
endCell constructor, without assumptions on the points in the chart. -/
theorem leaf (dom : Set ℂ) (hp : p = shifted V c (128*s)) (hd : p.natDegree ≤ d+1)
    (hu : d ≤ 16*u) (hs : 0 < s) (hs' : s ≤ 1)
    (hrow : Row (derivative p) d v (1/64) b e a)
    (hc : ‖p.coeff 0-y‖ ≤ e)
    (herr : a+e ≤ (mass d (1/64) (derivative p)+r)/128) (ha : 0 ≤ a) (hr : 0 < r)
    (hi' : lo ≤ (i:ℝ)*r ∧ (i:ℝ)*r ≤ hi)
    (h : Decision p v y b e a r lo hi u blocked) :
    Selector dom V u r i blocked c s := by
  refine .endCell ?_
  intro w _ hw
  let z := (w-c)/((128*s:ℝ):ℂ)
  have hz : ‖z‖ ≤ 1/64 := by
    have h₀ := close hw (s:=4*s) le_rfl
    unfold z
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
      div_le_iff₀ (by positivity)]
    linarith
  have hv := sound hp hd hu (by positivity) (by linarith) hrow hc herr ha hr hi' h hz
  have h₁ : ((128*s:ℝ):ℂ) ≠ 0 := by exact_mod_cast (show (128*s:ℝ) ≠ 0 by positivity)
  unfold z at hv
  rwa [mul_div_cancel₀ _ h₁,show c+(w-c) = w by ring] at hv

end
end CertifiedRoots.DyadicRecovery.Screen
