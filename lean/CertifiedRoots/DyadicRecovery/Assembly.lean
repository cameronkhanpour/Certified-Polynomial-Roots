import CertifiedRoots.DyadicRecovery.Orientation
import CertifiedRoots.DyadicRecovery.Trace
import CertifiedRoots.DyadicRecovery.Output

/-!
# From chart evidence to one list with both global errors

No regularity assumption is made on the input. The evidence required
for a covered zero consists of local model bounds, a normalization
identity, the two finite trace predicates, and the link from any emitted
witness to the actual stream. Each zero may use a different chart.
-/

namespace CertifiedRoots.DyadicRecovery.Assembly

open Finset Polynomial Oriented Boxes Trace FastStage2 TropicalStage1
noncomputable section

/-- Data and local conditions in one chosen chart. The polynomial q
already includes both real endpoint changes and normalization.
The mass exponent `D` plays the role of `C` in equation (A.1).
The parameter `J` is the common slope budget. -/
structure Evidence (q : ℂ[X]) (n J D T : ℕ) (present : ℂ → Prop) (stop : Prop) (z : ℂ) where
  reverse : Bool
  g : ℂ[X]
  base : ℕ → ℂ
  c : ℂ
  σ : ℂ
  r : ℂ
  p : ℂ[X]
  f : ℂ[X]
  V : ℂ[X]
  a : ℕ → ℂ
  d : ℕ
  m : ℕ
  E : ℕ
  u : ℕ
  i : ℤ
  marks : Set ℤ
  dom : Set ℂ
  emitted : Set ℂ
  R : ℝ
  s : ℝ
  orient : Links q g (model base n) reverse
  normed : ‖point reverse z‖ ≤ 1
  mass : (∑ j ∈ range (n+1), ‖base j‖)*(n:ℝ)^2 ≤ 2^D
  position : c+σ*r = point reverse z
  small : ‖σ‖ ≤ 1
  change : p = (model base n).comp (C c+C σ*X)
  degree : 0 < d ∧ d ≤ 2^T
  depth : J+D+30 ≤ m
  loss : E+u+9 ≤ J
  model_mass : (∑ j ∈ range (d+1), ‖a j‖)*((2:ℝ)^T)^2 ≤ 2^D
  domain : r ∈ dom
  unit : ‖r‖ ≤ 1
  margin : ‖r‖ + 1/(2:ℝ)^(T+6) ≤ R
  pre : ∀ x : ℂ, ‖x‖ ≤ R → ‖f.eval x - V.eval x‖ ≤ 1/2^(m+J+20)
  post : ∀ x : ℂ, ‖x‖ ≤ R → ‖p.eval x - (model a d).eval x‖ ≤ 1/2^(m+J+20)
  later : ‖f.eval r + (↑((i:ℝ)*(1/2^E)):ℂ) - p.eval r‖ ≤ 1/(2:ℝ)^(E+u+9+6)
  later_slope : ‖(derivative f).eval r - (derivative p).eval r‖ ≤ 1/(2:ℝ)^(E+u+9+6)
  chosen : i ∉ marks
  selection : Selector dom V u (1/2^E) i marks 0 1
  count : ¬ stop → Count dom emitted p a d (1/2^m) (1/2^(m+J+20)) 0 1 s
  start : 4 ≤ s
  store : ∀ x ∈ emitted, present (point reverse (c+σ*x))

variable {q : ℂ[X]} {n J D T : ℕ} {present : ℂ → Prop} {stop : Prop}

theorem local_conclusion {z : ℂ} (ev : Evidence q n J D T present stop z)
    (hn : (n:ℝ) ≤ 2^D) (ht : T+6 ≤ D) (hz : z ≠ 0) (hr : q.IsRoot z) :
    (¬ stop → present z) ∧ ¬ (derivative q).IsRoot z ∧
    ∀ w : ℂ, w ≠ 0 → q.IsRoot w → w ≠ z →
      1024 * (1/(2:ℝ)^(J+D+16)) * max ‖w‖ ‖z‖ < ‖w-z‖ := by
  have h₁ : ev.p.eval ev.r = 0 := by
    rw [ev.change,eval_comp,eval_add,eval_C,eval_mul,eval_C,eval_X,ev.position]
    exact ev.orient.root hz hr
  have hc := selected ev.selection ev.domain (unit_square ev.unit)
  have hα := selected_slope ev.p ev.f ev.V ev.r ev.loss
    (by have := ev.depth; omega) ev.margin hc ev.chosen ev.pre ev.later ev.later_slope h₁
  have slope : 1/(2:ℝ)^J < ‖(derivative (model ev.base n)).eval (point ev.reverse z)‖ := by
    rw [ev.change] at hα
    rw [← ev.position]
    exact hα.trans_le (chart_slope ev.small)
  refine ⟨?_,regular_at ev.base ev.orient hz hr ev.normed hn ev.mass slope⟩
  intro hs
  have hs' : 1/(2:ℝ)^ev.m ≤ ev.s :=
    (div_le_self (by norm_num : (0:ℝ) ≤ 1) (one_le_pow₀ (by norm_num))).trans
      (by linarith [ev.start])
  have he := complete_count ev.p ev.a ev.r ev.degree.1 ev.degree.2 ev.depth ht
    ev.model_mass h₁ ev.unit ev.margin hα.le ev.domain ev.post (ev.count hs) hs'
    (by linarith [ev.start]) (unit_square ev.unit)
  have h := ev.store ev.r he
  rwa [ev.position,twice] at h

/-- A stream may contain duplicates with arbitrarily many chart
overlaps. A prefix ending at the degree needs the selector trace
but no further count evidence. The relative separation, simplicity,
completeness of the list, and final accuracy are conclusions. -/
theorem all_roots {b : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hn : 0 < n) (ht : n < 2^T) (hD : T+6 ≤ D)
    (hB : b+2*T+2 ≤ J+D+16)
    {g : ℕ → ℝ} (hg : IsDiscreteConcave n g)
    (p : ℂ[X]) (ha : ∀ k ≤ n, ‖p.coeff k‖ ≤ Real.exp (g k))
    (h₀ : p.coeff 0 ≠ 0) (t : ℕ → ℝ)
    (ht0 : ∀ k ≤ n, 0 ≤ t k) (ht1 : ∀ k ≤ n, t k ≤ 1/(2:ℝ)^(b+3))
    (hq : q.natDegree = n)
    (hc : ∀ k ≤ n, q.coeff k = (((1+t k)/(1+t n) : ℝ) : ℂ) * p.coeff k)
    (xs : List (Entry q (1/(2:ℝ)^(J+D+16)) δ))
    (charts : ∀ z, q.IsRoot z →
       Nonempty (Evidence q n J D T (fun w => ∃ a ∈ xs, a.z = w) ((collect xs).length = n) z)) :
    ∃ h : (collect xs).length = n,
      Near n g p (prodPoly (p.coeff n) (row (collect xs) h Entry.x)) (1/(2:ℝ)^b) := by
  have hn' : (n:ℝ) ≤ 2^D :=
    (show (n:ℝ) ≤ 2^T by exact_mod_cast ht.le).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have nzq (z : ℂ) (hz : q.IsRoot z) : z ≠ 0 := by
    rintro rfl
    rw [IsRoot.def,← coeff_zero_eq_eval_zero,hc _ (Nat.zero_le n)] at hz
    have hp : 0 < 1+t 0 := by linarith [ht0 _ (Nat.zero_le n)]
    have hp' : 0 < 1+t n := by linarith [ht0 _ le_rfl]
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hp hp').ne') h₀) hz
  have done (z : ℂ) (hz : q.IsRoot z) :=
    local_conclusion (Classical.choice (charts z hz)) hn' hD (nzq z hz) hz
  have reg : Regular q (1/(2:ℝ)^(J+D+16)) δ := by
    refine ⟨hδ,by positivity,?_,?_⟩
    · exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    · intro z w hz hw hne
      exact (done w hw).2.2 z (nzq z hz) hz hne
  exact completed hn ht hB hg p ha h₀ t ht0 ht1 hq hc
    (fun z hz => (done z hz).2.1) reg xs (or_iff_not_imp_left.mpr (fun h z hz => (done z hz).1 h))

end
end CertifiedRoots.DyadicRecovery.Assembly
