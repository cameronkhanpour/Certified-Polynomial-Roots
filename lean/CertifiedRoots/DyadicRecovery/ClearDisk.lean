import CertifiedRoots.DyadicRecovery.Mass
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Clearance under local shortening

A zero-free polynomial need not have a single principal logarithm
on the large disk. Construct a holomorphic function with the correct
real part one linear factor at a time. Borel–Carathéodory on the
two disks gives a degree-independent lower bound at the inner circle.
-/

namespace CertifiedRoots.DyadicRecovery.ClearDisk

open Metric Polynomial

/-- For one linear factor, normalize at zero before taking its log. -/
lemma affine (a : ℂ) (ha : 20 ≤ ‖a‖) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 20) ∧
      ∀ z ∈ ball (0:ℂ) 20, (f z).re = Real.log ‖z-a‖ := by
  have ha0 : 0 < ‖a‖ := by linarith
  have hn : a ≠ 0 := norm_pos_iff.mp ha0
  have hlt (z : ℂ) (hz : z ∈ ball (0:ℂ) 20) : ‖z/a‖ < 1 := by
    rw [norm_div,div_lt_one ha0]
    exact (mem_ball_zero_iff.mp hz).trans_le ha
  refine ⟨fun z => Complex.log (-a)+Complex.log (1-z/a), ?_, ?_⟩
  · intro z hz
    apply DifferentiableAt.differentiableWithinAt
    refine (differentiableAt_const _).add (DifferentiableAt.clog (by fun_prop) ?_)
    rw [Complex.mem_slitPlane_iff]
    left
    simp only [Complex.sub_re,Complex.one_re]
    linarith [Complex.re_le_norm (z/a),hlt z hz]
  · intro z hz
    have hne : 1-z/a ≠ 0 := by
      have hw := hlt z hz
      intro he
      rw [← sub_eq_zero.mp he,norm_one] at hw
      linarith
    have heq : z-a = (-a)*(1-z/a) := by field_simp; ring
    rw [Complex.add_re,Complex.log_re,Complex.log_re,heq,norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr (neg_ne_zero.mpr hn)) (norm_ne_zero_iff.mpr hne)]

theorem potential (p : ℂ[X]) (hz : ∀ z ∈ ball (0:ℂ) 20, p.eval z ≠ 0) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 20) ∧
      ∀ z ∈ ball (0:ℂ) 20, (f z).re = Real.log ‖p.eval z‖ := by
  induction h : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    by_cases hc : p.natDegree = 0
    · refine ⟨fun _ => ↑(Real.log ‖p.coeff 0‖), differentiableOn_const _, ?_⟩
      intro z _
      conv_rhs => rw [eq_C_of_natDegree_eq_zero hc,eval_C]
      rw [Complex.ofReal_re]
    have hp : p ≠ 0 := by rintro rfl; simp at hc
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_root p (by
      intro he
      exact hc (by simp [natDegree,he]))
    have ha' : 20 ≤ ‖a‖ := le_of_not_gt fun e => hz a (mem_ball_zero_iff.mpr e) ha
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr ha
    have hq0 : q ≠ 0 := by rintro rfl; simp [hq] at hp
    have hd : q.natDegree < d := by
      rw [hq,natDegree_mul (X_sub_C_ne_zero _) hq0,natDegree_X_sub_C] at h
      omega
    have hprod (z : ℂ) (h' : z ∈ ball (0:ℂ) 20) : (z-a)*q.eval z ≠ 0 := by
      simpa [hq] using hz z h'
    have hqz : ∀ z ∈ ball (0:ℂ) 20, q.eval z ≠ 0 :=
      fun z h' => right_ne_zero_of_mul (hprod z h')
    obtain ⟨f,hf,hfa⟩ := affine a ha'
    obtain ⟨g,hg,hgq⟩ := ih q.natDegree hd q hqz rfl
    refine ⟨fun z => f z+g z,hf.add hg,?_⟩
    intro z h'
    rw [Complex.add_re,hfa z h',hgq z h',hq,eval_mul,eval_sub,eval_X,eval_C,norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr (left_ne_zero_of_mul (hprod z h')))
        (norm_ne_zero_iff.mpr (hqz z h'))]

lemma loss {f : ℂ → ℂ} {B R K : ℝ} {x y : ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 20))
    (hb : ∀ z ∈ ball (0:ℂ) 20, (f z).re < B)
    (hr : ‖x‖+R ≤ 20) (hxy : ‖y-x‖ < R)
    (hk : 2*‖y-x‖ ≤ (K-1)*(R-‖y-x‖)) :
    B - (f y).re ≤ K*(B - (f x).re) := by
  have hr0 : 0 < R := lt_of_le_of_lt (norm_nonneg _) hxy
  have hs (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : x+z ∈ ball (0:ℂ) 20 := by
    rw [mem_ball_zero_iff] at hz ⊢
    linarith [norm_add_le x z]
  have hm := sub_pos.mpr (hb x (mem_ball_zero_iff.mpr (by linarith)))
  let g := fun z => f (x+z) - f x
  have hg : DifferentiableOn ℂ g (ball 0 R) :=
    (hf.comp (show DifferentiableOn ℂ (fun z => x+z) (ball 0 R) by fun_prop)
      (fun z hz => hs z hz)).sub (differentiableOn_const _)
  have hgb : Set.MapsTo g (ball 0 R) {z | z.re ≤ B-(f x).re} := by
    intro z hz
    exact (show (g z).re ≤ B-(f x).re by
      rw [show g z = f (x+z)-f x by rfl,Complex.sub_re]
      linarith [hb _ (hs z hz)])
  have h := Complex.borelCaratheodory_zero hm hg hgb hr0
    (mem_ball_zero_iff.mpr hxy) (by simp [g])
  have hi : ‖g (y-x)‖ ≤ (K-1)*(B-(f x).re) := by
    apply h.trans
    rw [div_le_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_left hk hm.le]
  have lo := (neg_le_abs (g (y-x)).re).trans (Complex.abs_re_le_norm _)
  rw [show g (y-x) = f y-f x by simp [g]] at lo hi
  rw [Complex.sub_re] at lo
  linarith

/-- The point y of substantial mass need only be within radius one.
The disk about y of radius nineteen is contained in the given disk. -/
theorem protect (p : ℂ[X]) {x y : ℂ} {B : ℝ}
    (hz : ∀ z ∈ ball (0:ℂ) 20, p.eval z ≠ 0)
    (hb : ∀ z ∈ ball (0:ℂ) 20, Real.log ‖p.eval z‖ < B)
    (hx : ‖x‖ ≤ 16) (hy : ‖y‖ ≤ 1) :
    B - Real.log ‖p.eval x‖ ≤ 10*(B - Real.log ‖p.eval y‖) := by
  obtain ⟨f,hf,he⟩ := potential p hz
  have hi : ∀ z ∈ ball (0:ℂ) 20, (f z).re < B := fun z h => (he z h).trans_lt (hb z h)
  have h₁ := loss (x:=y) (y:=0) (R:=19) (K:=10/9) hf hi
    (by linarith) (by simpa using (show ‖y‖ < 19 by linarith))
    (by rw [zero_sub,norm_neg]; linarith)
  have h₂ := loss (x:=0) (y:=x) (R:=20) (K:=9) hf hi (by simp)
    (by simpa using (show ‖x‖ < 20 by linarith)) (by rw [sub_zero]; linarith)
  rw [← he x (mem_ball_zero_iff.mpr (by linarith)),← he y (mem_ball_zero_iff.mpr (by linarith))]
  linarith

end CertifiedRoots.DyadicRecovery.ClearDisk
