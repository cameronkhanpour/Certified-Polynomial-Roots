import CertifiedRoots.DyadicRecovery.Survival
import CertifiedRoots.DyadicRecovery.Slope

/-!
# Traversal of the two finite quadtrees

A trace records the mathematical facts certified at each leaf of
a completed search. A boundary point need not have a unique child.
The count tree is separate from the selector tree and may stop at
different cells, with a different model of the chosen polynomial.
-/

namespace CertifiedRoots.DyadicRecovery.Trace

open Polynomial Finset
noncomputable section

def square (x w : ℂ) (b : ℝ) := |x.re-w.re| ≤ b ∧ |x.im-w.im| ≤ b

def offset (b : ℝ) (i j : Bool) : ℂ :=
  ⟨if i then b/2 else -b/2,if j then b/2 else -b/2⟩

lemma half {x w b : ℝ} (h : |x-w| ≤ b) :
    ∃ i : Bool, |x-(w+if i then b/2 else -b/2)| ≤ b/2 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  by_cases hx : w ≤ x
  · refine ⟨true,?_⟩
    simp only [ite_true,abs_le]
    constructor <;> linarith
  · refine ⟨false,?_⟩
    simp only [Bool.false_eq_true,ite_false,abs_le]
    constructor <;> linarith

lemma child {x w : ℂ} {b : ℝ} (h : square x w b) :
    ∃ i j, square x (w+offset b i j) (b/2) := by
  obtain ⟨i,hi⟩ := half h.1
  obtain ⟨j,hj⟩ := half h.2
  exact ⟨i,j,hi,hj⟩

lemma unit_square {x : ℂ} (h : ‖x‖ ≤ 1) : square x 0 1 := by
  simpa [square] using And.intro ((Complex.abs_re_le_norm x).trans h)
    ((Complex.abs_im_le_norm x).trans h)

lemma close {x w : ℂ} {b s : ℝ} (h : square x w b) (hs : 4*b ≤ s) :
    ‖x-w‖ ≤ 3*s/8 := by
  have hr : |(x-w).re| ≤ s/4 := h.1.trans (by linarith)
  have hi : |(x-w).im| ≤ s/4 := h.2.trans (by linarith)
  have ht : ‖x-w‖^2 ≤ 2*(s/4)^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) hr 2,pow_le_pow_left₀ (abs_nonneg _) hi 2,
      sq_abs (x-w).re,sq_abs (x-w).im]
  have hs' := (abs_nonneg _).trans hr
  nlinarith [sq_nonneg s]

/-- A settled leaf protects every point in its square that belongs to
the domain. The theorem below does not assume which leaf contains x. -/
inductive Selector (dom : Set ℂ) (V : ℂ[X]) (u : ℕ) (r : ℝ) (i : ℤ)
    (marks : Set ℤ) : ℂ → ℝ → Prop where
  | endCell {w : ℂ} {b : ℝ}
      (hs : ∀ x ∈ dom, square x w b → Settled V x u r i marks) :
      Selector dom V u r i marks w b
  | branch {w : ℂ} {b : ℝ}
      (cs : ∀ j k, Selector dom V u r i marks (w+offset b j k) (b/2)) :
      Selector dom V u r i marks w b

lemma selected {dom : Set ℂ} {V : ℂ[X]} {u : ℕ} {r b : ℝ} {i : ℤ}
    {marks : Set ℤ} {w x : ℂ} (tr : Selector dom V u r i marks w b)
    (hx : x ∈ dom) (hb : square x w b) : Settled V x u r i marks := by
  induction tr with
  | endCell h => exact h x hx hb
  | branch _ ih =>
    obtain ⟨j,k,hh⟩ := child hb
    exact ih j k hh

def Dominates (v : ℕ → ℂ) (d : ℕ) (ξ : ℝ) :=
  (∑ j ∈ (range (d+1)).erase 1, components (v j)) + ξ + ξ <
    max |(v 1).re| |(v 1).im|

/-- emitted is a set of *witnesses*. Their numerical representatives
are allowed to differ. s is the radius of the test disk, b is the
half side of its square. -/
inductive Count (dom emitted : Set ℂ) (p : ℂ[X]) (a : ℕ → ℂ)
    (d : ℕ) (h ξ : ℝ) : ℂ → ℝ → ℝ → Prop where
  | outside {w : ℂ} {b s : ℝ} (ho : ∀ x ∈ dom, ¬square x w b) :
      Count dom emitted p a d h ξ w b s
  | constantGap {w : ℂ} {b s : ℝ}
      (hc : ∀ x ∈ dom, square x w b → ξ < ‖(model a d).eval x‖) :
      Count dom emitted p a d h ξ w b s
  | empty {w : ℂ} {b s : ℝ}
      (hz : ∀ x : ℂ, ‖x-w‖ < s/2 → (model a d).eval x ≠ 0) :
      Count dom emitted p a d h ξ w b s
  -- The base test discards at computed mass 2^16 ξ. The
  -- multiscale test discards at ξ. Allow the rounding error in both.
  | small {w : ℂ} {b s : ℝ}
      (hsmall : (∑ i ∈ range (d+1), ‖jet a d w s i‖) ≤ 131072*ξ) :
      Count dom emitted p a d h ξ w b s
  | early {w : ℂ} {b s : ℝ} (z : ℂ) (he : z ∈ emitted)
      (radius : ℝ) (hw : 2*b ≤ radius)
      (only : ∀ x : ℂ, ‖x-w‖ ≤ radius → p.eval x = 0 → x = z) :
      Count dom emitted p a d h ξ w b s
  | terminal {w : ℂ} {b : ℝ} (v : ℕ → ℂ)
      (ht : (∑ i ∈ range (d+1), components (v i - jet a d w h i)) ≤ ξ)
      (htest : (∃ x ∈ dom, square x w b) → Dominates v d ξ → ∃ z ∈ emitted, ‖z-w‖ ≤ h ∧ p.eval z = 0) :
      Count dom emitted p a d h ξ w b h
  | branch {w : ℂ} {b s : ℝ} (hs : 2*h ≤ s)
      (cs : ∀ j k, Count dom emitted p a d h ξ (w+offset b j k) (b/2) (s/2)) :
      Count dom emitted p a d h ξ w b s

theorem complete_count (p : ℂ[X]) (a : ℕ → ℂ) (r : ℂ)
    {d m J D T : ℕ} {R : ℝ} (h1 : 0 < d) (hd : d ≤ 2^T)
    (hm : J+D+30 ≤ m) (ht : T+6 ≤ D)
    (hmass : (∑ i ∈ range (d+1), ‖a i‖)*((2:ℝ)^T)^2 ≤ 2^D)
    (hr : p.eval r = 0) (hu : ‖r‖ ≤ 1) (hdomain : ‖r‖+1/(2:ℝ)^(T+6) ≤ R)
    (ha : 1/(2:ℝ)^J ≤ ‖(derivative p).eval r‖)
    {dom emitted : Set ℂ} (hrd : r ∈ dom)
    (he : ∀ z : ℂ, ‖z‖ ≤ R → ‖p.eval z - (model a d).eval z‖ ≤ 1/2^(m+J+20))
    {w : ℂ} {b s : ℝ}
    (tr : Count dom emitted p a d (1/2^m) (1/2^(m+J+20)) w b s)
    (hs : 1/(2:ℝ)^m ≤ s) (hs' : 4*b ≤ s) (hc : square r w b) :
    r ∈ emitted := by
  obtain ⟨x,hx,_,hpath⟩ :=
    survive_count p a r h1 hd hm ht hmass hr hu hdomain ha he
  have hα := lt_of_lt_of_le (by positivity : 0 < 1/(2:ℝ)^J) ha
  induction tr with
  | outside ho => exact (ho r hrd hc).elim
  | constantGap hgap =>
    have hm := he r (by linarith [show 0 < 1/(2:ℝ)^(T+6) by positivity])
    rw [hr, zero_sub, norm_neg] at hm
    exact False.elim ((hgap r hrd hc).not_ge hm)
  | empty hz => exact (hz x (hpath _ _ hs (close hc hs')).1 hx).elim
  | @small w b s hsmall =>
    have hbig := (hpath w s hs (close hc hs')).2.trans hsmall
    have hl := (linear_slack (m:=m) (C:=D) (T:=T) (by omega) (by omega) ha).2.1
    have hg := mul_le_mul_of_nonneg_left hs hα.le
    exfalso
    linarith [show 0 < 1/(2:ℝ)^(m+J+20) by positivity]
  | @early w b s z hz radius hw only =>
    have hh : ‖r-w‖ ≤ 3*(4*b)/8 := close hc le_rfl
    rw [only r (by linarith [(abs_nonneg _).trans hc.1]) hr]
    exact hz
  | @terminal w b v htr htest =>
    obtain ⟨hdom,_,_,hone⟩ :=
      uniform_disk p a v w r h1 hd hm ht hmass hr hu hdomain ha (close hc hs') he htr
    have pass : Dominates v d (1/2^(m+J+20)) :=
      lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hdom
    obtain ⟨z,hz,hzw,hzp⟩ := htest ⟨r,hrd,hc⟩ pass
    rwa [hone _ hzw hzp] at hz
  | branch hstep _ ih =>
    obtain ⟨j,k,hchild⟩ := child hc
    exact ih j k (by linarith) (by linarith) hchild

/-- Combine the two trees. The root of the fully changed polynomial
is the only zero required in the hypotheses. A model zero, a
nonvanishing slope, and an emitted witness all follow. -/
theorem selected_and_counted (V f p : ℂ[X]) (a : ℕ → ℂ) (r : ℂ)
    {d m J D T E u : ℕ} {R s : ℝ} {i : ℤ} {marks : Set ℤ}
    {dom emitted : Set ℂ} (h1 : 0 < d) (hd : d ≤ 2^T)
    (hm : J+D+30 ≤ m) (ht : T+6 ≤ D) (hJ : E+u+9 ≤ J)
    (hmass : (∑ j ∈ range (d+1), ‖a j‖)*((2:ℝ)^T)^2 ≤ 2^D)
    (hr : p.eval r = 0) (hrd : r ∈ dom) (hu : ‖r‖ ≤ 1)
    (hdomain : ‖r‖+1/(2:ℝ)^(T+6) ≤ R)
    (hp : ∀ z : ℂ, ‖z‖ ≤ R → ‖f.eval z - V.eval z‖ ≤ 1/2^(m+J+20))
    (he : ∀ z : ℂ, ‖z‖ ≤ R → ‖p.eval z - (model a d).eval z‖ ≤ 1/2^(m+J+20))
    (hv : ‖f.eval r + (↑((i:ℝ)*(1/2^E)):ℂ) - p.eval r‖ ≤ 1/(2:ℝ)^(E+u+9+6))
    (hdf : ‖(derivative f).eval r - (derivative p).eval r‖ ≤ 1/(2:ℝ)^(E+u+9+6))
    (hi : i ∉ marks) (sel : Selector dom V u (1/2^E) i marks 0 1)
    (cnt : Count dom emitted p a d (1/2^m) (1/2^(m+J+20)) 0 1 s)
    (hs : 4 ≤ s) :
    1/(2:ℝ)^J < ‖(derivative p).eval r‖ ∧ r ∈ emitted := by
  have hc := selected sel hrd (unit_square hu)
  have ha := selected_slope p f V r hJ (by omega) hdomain hc hi hp hv hdf hr
  have hs' : 1/(2:ℝ)^m ≤ s :=
    (div_le_self (by norm_num : (0:ℝ) ≤ 1) (one_le_pow₀ (by norm_num))).trans
      (by linarith)
  exact ⟨ha, complete_count p a r h1 hd hm ht hmass hr hu hdomain ha.le hrd he cnt
    hs' (by linarith) (unit_square hu)⟩

end
end CertifiedRoots.DyadicRecovery.Trace
