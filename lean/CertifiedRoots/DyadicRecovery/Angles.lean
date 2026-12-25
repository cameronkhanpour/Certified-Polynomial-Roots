import CertifiedRoots.DyadicRecovery.Cell
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The integer half-angle table

The hypotheses on a rounded square root and a division are the two
integer bracketing specifications, expressed on a grid of spacing v.
The cosine errors remain bounded without a dependence on the order.
-/

namespace CertifiedRoots.DyadicRecovery.Angles

noncomputable section
open Real

structure Step (v x y X Y : ℝ) : Prop where
  pos : 0 ≤ X
  lo : X^2 ≤ (1+x)/2
  hi : (1+x)/2 ≤ (X+v)^2
  den₀ : 2*X*Y ≤ y
  den₁ : y ≤ 2*X*(Y+v)

structure Good (v θ x y : ℝ) : Prop where
  pos : 0 ≤ x
  cosine : |x-cos θ| ≤ 2*v
  sine : |y-sin θ| ≤ 24*v

lemma first (v : ℝ) (hv : 0 ≤ v) : Good v (π/2) 0 1 := by
  constructor <;> simp [Real.cos_pi_div_two,Real.sin_pi_div_two] <;> positivity

lemma root_bound {v a b : ℝ} (hv : 0 ≤ v) (_ha : 1/2 ≤ a) (hb : 1/2 ≤ b)
    (h : a^2-b^2 ≤ v) : a-b ≤ v := by
  by_contra! h'
  have ht := mul_le_mul_of_nonneg_left (show 1 ≤ a+b by linarith)
    (show 0 ≤ a-b by linarith)
  nlinarith

lemma cos_step {v θ x y X Y : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/1024)
    (ht : 0 ≤ θ) (ht' : θ ≤ π/2) (a : Good v θ x y) (s : Step v x y X Y) :
    7/10 ≤ X ∧ |X - cos (θ/2)| ≤ 2*v := by
  have hx : 7/10 ≤ X := by
    by_contra! h
    have he := mul_self_lt_mul_self (show 0 ≤ X+v by linarith [s.pos])
      (show X+v < 701/1000 by linarith)
    nlinarith [s.hi,a.pos]
  have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [Real.pi_pos] : -(π/2) ≤ θ) ht'
  have hb := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [Real.pi_pos] : -(π/2) ≤ θ/2) (by linarith)
  have id : cos (θ/2)^2 = (1+cos θ)/2 := by
    rw [Real.cos_half (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
        Real.sq_sqrt (by linarith)]
  have hb' : 1/2 ≤ cos (θ/2) := by nlinarith
  obtain ⟨h₁,h₂⟩ := abs_le.mp a.cosine
  have lo : cos (θ/2)-(X+v) ≤ v :=
    root_bound hv hb' (by linarith) (by linarith [s.hi])
  have hi : X-cos (θ/2) ≤ v :=
    root_bound hv (by linarith) hb' (by linarith [s.lo])
  exact ⟨hx,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem halve {v θ x y X Y : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/1024)
    (ht : 0 ≤ θ) (ht' : θ ≤ π/2) (a : Good v θ x y) (s : Step v x y X Y) :
    Good v (θ/2) X Y := by
  obtain ⟨hx,hc⟩ := cos_step hv hv' ht ht' a s
  refine ⟨s.pos,hc,?_⟩
  have h : sin θ = 2*sin (θ/2)*cos (θ/2) := by
    have e := Real.sin_two_mul (θ/2)
    rwa [show 2*(θ/2) = θ by ring] at e
  have hm : |(X-cos (θ/2))*sin (θ/2)| ≤ 2*v := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hc
  obtain ⟨hm₁,hm₂⟩ := abs_le.mp hm
  obtain ⟨h₁,h₂⟩ := abs_le.mp a.sine
  have h₃ := mul_le_mul_of_nonneg_right hx hv
  have h₄ : 0 < 2*X := by linarith
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ h₄
    linarith [s.den₁]
  · apply le_of_mul_le_mul_left _ h₄
    linarith [s.den₀]

theorem successive {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/1024) (x y : ℕ → ℝ)
    (h₀ : x 0 = 0) (h₁ : y 0 = 1)
    (step : ∀ i, Step v (x i) (y i) (x (i+1)) (y (i+1))) (i : ℕ) :
    Good v (π/2/2^i) (x i) (y i) := by
  induction i with
  | zero => simpa [h₀,h₁] using first v hv
  | succ i ih =>
    have hi : π/2/2^i ≤ π/2 :=
      div_le_self (by positivity) (one_le_pow₀ (by norm_num))
    rw [show π/2/2^(i+1) = π/2/2^i/2 by rw [pow_succ]; ring]
    exact halve hv hv' (by positivity) hi ih (step i)

lemma step_distance {v θ x y : ℝ} (a : Good v θ x y) :
    ‖(⟨x,y⟩ : ℂ) - Complex.exp (θ * Complex.I)‖ ≤ 26*v := by
  rw [Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.sub_im,Complex.add_im,
    Complex.mul_im,mul_zero,add_zero,sub_zero,mul_one,zero_add]
  linarith [a.cosine,a.sine]

/-- Odd powers multiply by the half-angle step. Even powers can be
treated as exact multiplication by one. -/
lemma next_power {v : ℝ} (hv : 0 ≤ v) (i : ℕ) (hi : 64*i*v ≤ 1)
    (x t y z u : ℂ) (hz : ‖z‖ = 1) (hu : ‖u‖ = 1)
    (hx : ‖x-z‖ ≤ 64*i*v) (ht : ‖t-u‖ ≤ 26*v) (hy : ‖y-x*t‖ ≤ 2*v) :
    ‖y-z*u‖ ≤ 64*((i:ℝ)+1)*v := by
  have hm : ‖x‖ ≤ 2 := by linarith [norm_sub_norm_le x z]
  have h₁ : ‖x*t-z*u‖ ≤ 2*(26*v)+64*i*v := by
    rw [show x*t-z*u = x*(t-u)+(x-z)*u by ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul,hu,mul_one]
    exact add_le_add (mul_le_mul hm ht (norm_nonneg _) (by norm_num)) hx
  exact (norm_sub_le_norm_sub_add_norm_sub y (x*t) (z*u)).trans (by linarith)

end
end CertifiedRoots.DyadicRecovery.Angles
