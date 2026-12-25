import CertifiedRoots.DyadicRecovery.Separation
import CertifiedRoots.DyadicRecovery.Boxes
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# From the two disk orientations to simplicity and separation

The polynomial used for a covering chart is the changed polynomial
times a constant, possibly reversed. The multiplier on the reciprocal
side contains a power of the variable. It need not be bounded below:
the nonvanishing derivative is obtained first on the chart.
-/

namespace CertifiedRoots.DyadicRecovery.Oriented

open Polynomial Finset Filter
open scoped Topology
noncomputable section

def point (reverse : Bool) (z : ℂ) : ℂ := if reverse then z⁻¹ else z

@[simp] lemma twice (b : Bool) (z : ℂ) : point b (point b z) = z := by
  cases b <;> simp [point]

lemma nz (b : Bool) {z : ℂ} (h : z ≠ 0) : point b z ≠ 0 := by
  cases b <;> simp [point,h]

lemma different (b : Bool) {z w : ℂ} (hne : z ≠ w) : point b z ≠ point b w := by
  intro h
  exact hne (by simpa using congrArg (point b) h)

lemma differentiable (b : Bool) {z : ℂ} (h : z ≠ 0) :
    ∃ d, HasDerivAt (point b) d z := by
  cases b with
  | false => exact ⟨1,hasDerivAt_id z⟩
  | true => exact ⟨_,hasDerivAt_inv h⟩

/-- The right side of the normalized identity is defined only away
from zero, enough for the chain rule at every nonzero point. -/
def Links (q g F : ℂ[X]) (b : Bool) : Prop :=
  ∀ x : ℂ, x ≠ 0 → F.eval x = g.eval x * q.eval (point b x)

variable {q g F : ℂ[X]} {b : Bool} {z w : ℂ}

lemma Links.root (link : Links q g F b) (hz : z ≠ 0) (hr : q.IsRoot z) :
    F.eval (point b z) = 0 := by
  rw [link _ (nz b hz),twice,show q.eval z = 0 from hr,mul_zero]

lemma Links.simple (link : Links q g F b) (hz : z ≠ 0) (hr : q.IsRoot z)
    (hs : (derivative F).eval (point b z) ≠ 0) :
    ¬ (derivative q).IsRoot z := by
  intro h
  obtain ⟨d,hd⟩ := differentiable b (nz b hz)
  have hq : (derivative q).eval (point b (point b z)) = 0 := by rwa [twice]
  have hv : q.eval (point b (point b z)) = 0 := by rw [twice]; exact hr
  have h₁ := (q.hasDerivAt _).comp (point b z) hd
  have h₂ := (g.hasDerivAt _).mul h₁
  have hm : (fun x => F.eval x) =ᶠ[𝓝 (point b z)]
      ((fun x => g.eval x) * ((fun x => q.eval x) ∘ point b)) := by
    filter_upwards [eventually_ne_nhds (nz b hz)] with t ht
    exact link t ht
  have hn := (F.hasDerivAt _).unique (h₂.congr_of_eventuallyEq hm)
  exact hs (by simpa [Function.comp_apply,hq,hv,show q.eval z = 0 from hr,
    show (derivative q).eval z = 0 from h] using hn)

lemma transport {α : ℝ} (hz : z ≠ 0) (hw : w ≠ 0)
    (h : α * max ‖point b z‖ ‖point b w‖ < ‖point b z-point b w‖) :
    α * max ‖z‖ ‖w‖ < ‖z-w‖ := by
  cases b
  · exact h
  · exact (separation_reciprocal hz hw α).mp h

lemma chart_slope {F : ℂ[X]} {c σ r : ℂ} (hs : ‖σ‖ ≤ 1) :
    ‖(derivative (F.comp (C c + C σ*X))).eval r‖ ≤
      ‖(derivative F).eval (c+σ*r)‖ := by
  rw [derivative_comp,eval_mul,eval_comp]
  simp only [derivative_add,derivative_C,derivative_C_mul,derivative_X,zero_add,mul_one,
    eval_C,eval_add,eval_mul,eval_X,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hs

/-- The orientation need only be chosen for w. Its companion z can be
arbitrarily far outside the chosen unit disk. -/
theorem regular_at {n J D : ℕ} (a : ℕ → ℂ)
    (link : Links q g (model a n) b) (hw : w ≠ 0) (hr : q.IsRoot w)
    (hu : ‖point b w‖ ≤ 1)
    (hn : (n:ℝ) ≤ 2^D)
    (ha : (∑ j ∈ range (n+1), ‖a j‖)*(n:ℝ)^2 ≤ 2^D)
    (hs : 1/(2:ℝ)^J < ‖(derivative (model a n)).eval (point b w)‖) :
    ¬ (derivative q).IsRoot w ∧
    ∀ z : ℂ, z ≠ 0 → q.IsRoot z → z ≠ w →
      1024 * (1/(2:ℝ)^(J+D+16)) * max ‖z‖ ‖w‖ < ‖z-w‖ := by
  have hp := lt_trans (by positivity : 0 < 1/(2:ℝ)^J) hs
  refine ⟨link.simple hw hr (norm_pos_iff.mp hp),?_⟩
  intro z hz hzq hne
  have h := oriented_separation a _ _ hu hn ha hs.le (link.root hw hr)
    (link.root hz hzq) (different b hne)
  refine lt_of_le_of_lt ?_ (transport hz hw h)
  exact mul_le_mul_of_nonneg_right (Boxes.grid 0 J D).2.le
    (le_max_of_le_left (norm_nonneg _))

end
end CertifiedRoots.DyadicRecovery.Oriented
