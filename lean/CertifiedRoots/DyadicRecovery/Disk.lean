import CertifiedRoots.DyadicRecovery.Terminal
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

/-!
# A one-root disk by linear dominance

We prove the instance of Rouché needed for dyadic recovery without assuming a root
counting principle. A holomorphic function vanishing at zero cannot have
strictly positive real part on the unit circle. Apply this first to the
reciprocal in the no-root case, then to a quotient with two factors
reflected outside the disk. These two arguments include repeated roots.
-/

namespace CertifiedRoots.DyadicRecovery

open Polynomial Metric ComplexConjugate

/-- Maximum modulus on the exponential of the negative function. -/
lemma half_plane_obstruction {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (closedBall 0 1)) (h0 : f 0 = 0)
    (h : ∀ z : ℂ, ‖z‖ = 1 → 0 < (f z).re) : False := by
  have hg : DiffContOnCl ℂ (fun z => Complex.exp (-f z)) (ball (0:ℂ) 1) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0:ℂ) one_ne_zero]
    exact hd.neg.cexp
  have hm : (0:ℂ) ∈ ball (0:ℂ) 1 := by simp
  obtain ⟨z,hz,hmax⟩ :=
    Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball ⟨0,hm⟩ hg
  rw [frontier_ball (0:ℂ) one_ne_zero, mem_sphere, dist_zero_right] at hz
  have hl : ‖Complex.exp (-f 0)‖ ≤ ‖Complex.exp (-f z)‖ := hmax (subset_closure hm)
  have hr : ‖Complex.exp (-f z)‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff, Complex.neg_re]
    exact neg_neg_of_pos (h z hz)
  simp [h0] at hl
  exact (not_lt_of_ge hl) hr

private lemma acute {a b : ℂ} (h : ‖a-b‖ < ‖b‖) : 0 < (a*conj b).re := by
  have hs : Complex.normSq (a-b) < Complex.normSq b := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (a-b)]
  rw [Complex.normSq_sub] at hs
  linarith [Complex.normSq_nonneg a]

private lemma reflected_ne {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - conj a * z ≠ 0 := by
  have ht : ‖conj a * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt ha
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at ht
  exact (lt_irrefl _) ht

private lemma circle_pair {z : ℂ} (h : ‖z‖ = 1) (a : ℂ) :
    1 - conj a*z = z * conj (z-a) := by
  have hh : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,h]; norm_num
  rw [map_sub, mul_sub, hh, mul_comm z]

/-- A product with two interior linear factors violates the strict
positive projection on the boundary, even when both factors coincide. -/
theorem at_most_one {p r : ℂ[X]} {b a c : ℂ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → 0 < (p.eval z * conj (b*z)).re)
    (ha : ‖a‖ < 1) (hc : ‖c‖ < 1)
    (hp : p = (X-C a)*((X-C c)*r)) : False := by
  let d := fun z : ℂ => (1 - conj a*z)*(1 - conj c*z)
  have hn (z : ℂ) (hz : ‖z‖ ≤ 1) : d z ≠ 0 :=
    mul_ne_zero (reflected_ne ha hz) (reflected_ne hc hz)
  let f := fun z : ℂ => z * r.eval z * conj b / d z
  have hdiff : DifferentiableOn ℂ f (closedBall 0 1) := by
    have hd : Differentiable ℂ d := by unfold d; fun_prop
    exact ((differentiable_id.mul r.differentiable).mul_const (conj b)).differentiableOn.div
      hd.differentiableOn fun z hz => hn z (by simpa using hz)
  apply half_plane_obstruction hdiff (by simp [f])
  intro z hz
  have hz' : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  have he : f z * ↑(Complex.normSq (z-a)*Complex.normSq (z-c)) =
      p.eval z * conj (b*z) := by
    unfold f
    rw [div_mul_eq_mul_div, div_eq_iff (hn z hz.le)]
    unfold d
    rw [circle_pair hz a, circle_pair hz c, Complex.ofReal_mul, ← Complex.mul_conj,
        ← Complex.mul_conj, hp, eval_mul, eval_mul, eval_sub, eval_sub, eval_X,
        eval_C, eval_C, map_mul]
    calc
      _ = z * r.eval z * conj b * ((z-a)*conj (z-a)*((z-c)*conj (z-c))) *
            (z * conj z) := by rw [hz',mul_one]
      _ = _ := by ring
  have ht := h z hz
  rw [← he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at ht
  exact pos_of_mul_pos_left ht (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))

/-- If the boundary has positive projection on `b z` then the disk
contains a root. This direction needs no factor theorem. -/
theorem at_least_one {p : ℂ[X]} {b : ℂ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → 0 < (p.eval z * conj (b*z)).re) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ p.eval z = 0 := by
  by_contra! he
  have hd : DifferentiableOn ℂ (fun z : ℂ => b*z / p.eval z) (closedBall 0 1) := by
    exact (differentiable_id.const_mul b).differentiableOn.div p.differentiable.differentiableOn
      fun z hz => he z (by simpa using hz)
  apply half_plane_obstruction hd (by simp)
  intro z hz
  have ht := h z hz
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add] at ht
  rw [Complex.div_re, ← add_div]
  apply div_pos _ (Complex.normSq_pos.mpr (he z hz.le))
  linarith

/-- Strict linear dominance on a circle certifies exactly one simple
root inside and no other root anywhere in the closed disk. -/
theorem linear_disk {p : ℂ[X]} {b : ℂ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z - b*z‖ < ‖b‖) :
    ∃ a : ℂ, ‖a‖ < 1 ∧ p.eval a = 0 ∧ (derivative p).eval a ≠ 0 ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → p.eval z = 0 → z = a := by
  have hpos (z : ℂ) (hz : ‖z‖ = 1) : 0 < (p.eval z * conj (b*z)).re := by
    apply acute
    simpa [norm_mul, hz] using h z hz
  have interior (z : ℂ) (hz : ‖z‖ ≤ 1) (hr : p.eval z = 0) : ‖z‖ < 1 := by
    apply lt_of_le_of_ne hz
    intro he
    have := hpos z he
    simp [hr] at this
  obtain ⟨a,ha,h0⟩ := at_least_one hpos
  have hi := interior a ha h0
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot a from h0)
  have hn (z : ℂ) (hz : ‖z‖ ≤ 1) : q.eval z ≠ 0 := by
    intro hu
    have hzp : p.eval z = 0 := by rw [hq, eval_mul, hu, mul_zero]
    obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr (show q.IsRoot z from hu)
    exact at_most_one hpos hi (interior z hz hzp) (hq.trans (by rw [hr]))
  refine ⟨a,hi,h0,?_,?_⟩
  · simpa [hq,derivative_mul] using hn a ha
  intro z hz he
  rw [hq, eval_mul, eval_sub, eval_X, eval_C] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (hn z hz))

/-- This is the actual mixed majorant used by the integer kernel. The
linear term uses a maximum, the other terms use sums. The outward
allowance is uniform on the translated unit circle. `p` denotes the
exact function in the chosen coordinates, not the stored approximation. -/
theorem computed_disk {p : ℂ[X]} (v : ℕ → ℂ) {k : ℕ} (hk : 1 < k)
    {err : ℝ} (he : ∀ z : ℂ, ‖z‖ = 1 →
      ‖p.eval z - ∑ j ∈ Finset.range k, v j * z^j‖ ≤ err)
    (ht : (∑ j ∈ (Finset.range k).erase 1, (|(v j).re| + |(v j).im|)) + err <
      max |(v 1).re| |(v 1).im|) :
    ∃ a : ℂ, ‖a‖ < 1 ∧ p.eval a = 0 ∧ (derivative p).eval a ≠ 0 ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → p.eval z = 0 → z = a := by
  refine linear_disk (b := v 1) fun z hz => ?_
  let w := fun j : ℕ => v j * z^j
  have hw : (∑ j ∈ Finset.range k, v j * z^j) =
      (∑ j ∈ (Finset.range k).erase 1, w j) + v 1*z := by
    simpa [w] using (Finset.sum_erase_add _ w (Finset.mem_range.mpr hk)).symm
  have hv : ‖∑ j ∈ (Finset.range k).erase 1, w j‖ ≤
      ∑ j ∈ (Finset.range k).erase 1, (|(v j).re| + |(v j).im|) := by
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
    simp only [w, norm_mul, norm_pow, hz, one_pow, mul_one]
    exact Complex.norm_le_abs_re_add_abs_im _
  have hl := he z hz
  rw [hw, add_comm, ← sub_sub] at hl
  have hnorm : max |(v 1).re| |(v 1).im| ≤ ‖v 1‖ :=
    max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
  have hs := norm_add_le (p.eval z - v 1*z - ∑ j ∈ (Finset.range k).erase 1, w j)
    (∑ j ∈ (Finset.range k).erase 1, w j)
  rw [sub_add_cancel] at hs
  linarith

/-- A terminal cell, in the original affine chart. Slope and tail
bounds are the constants checked by `final_linear`. The conclusion is
a root of the genuine polynomial inside the physical disk together with
uniqueness on its closure and simplicity. -/
theorem terminal_disk (p : ℂ[X]) (origin scale : ℂ) (hs : scale ≠ 0)
    (v : ℕ → ℂ) {k : ℕ} (hk : 1 < k) {A Q ξ d e : ℝ}
    (ha : 0 < A) (hq : Q ≤ A/2^24) (hx : ξ ≤ A/2^20)
    (hd : d ≤ ξ) (he : e ≤ ξ)
    (h1 : (2/3)*(A-Q-d)-e ≤ max |(v 1).re| |(v 1).im|)
    (h0 : (∑ j ∈ (Finset.range k).erase 1, (|(v j).re| + |(v j).im|)) ≤
      (3/2)*(3*A/8+Q+ξ+8*Q)+e)
    (hmodel : ∀ z : ℂ, ‖z‖ = 1 →
      ‖p.eval (origin+scale*z) - ∑ j ∈ Finset.range k, v j*z^j‖ ≤ e+ξ) :
    ∃ a : ℂ, ‖a-origin‖ < ‖scale‖ ∧ p.eval a = 0 ∧ (derivative p).eval a ≠ 0 ∧
      ∀ w : ℂ, ‖w-origin‖ ≤ ‖scale‖ → p.eval w = 0 → w = a := by
  let f := C origin + C scale * X
  have hef (z : ℂ) : f.eval z = origin+scale*z := by simp [f]
  have hh (z : ℂ) (hz : ‖z‖ = 1) :
      ‖(p.comp f).eval z - ∑ j ∈ Finset.range k, v j*z^j‖ ≤ e+ξ := by
    rw [eval_comp, hef]
    exact hmodel z hz
  have hc := final_linear ha hq hx hd he h1 h0
  obtain ⟨z,hz,hroot,hder,honly⟩ := computed_disk v hk hh (by linarith)
  rw [eval_comp, hef] at hroot
  rw [derivative_comp, eval_mul, eval_comp, hef] at hder
  refine ⟨origin+scale*z,?_,hroot, right_ne_zero_of_mul hder,?_⟩
  · rw [add_sub_cancel_left, norm_mul]
    exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hs) hz
  intro w hw hr
  have hw' : ‖(w-origin)/scale‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hs)]
    exact hw
  have hid : origin + scale*((w-origin)/scale) = w := by
    rw [mul_div_cancel₀ _ hs]; ring
  have hun : (p.comp f).eval ((w-origin)/scale) = 0 := by
    rw [eval_comp, hef, hid, hr]
  rw [← honly _ hw' hun, hid]

end CertifiedRoots.DyadicRecovery
