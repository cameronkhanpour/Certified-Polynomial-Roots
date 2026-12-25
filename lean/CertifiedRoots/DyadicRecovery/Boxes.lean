import CertifiedRoots.DyadicRecovery.Separation

/-!
# The exact spatial index

A representative is within ρ/16 of its true nonzero root in relative
error. A dyadic scale is a lower bound for the peak component with a
strict upper bound twice as large. Only three consecutive scales and
a square of nine integer keys per scale are probed.
-/

namespace CertifiedRoots.DyadicRecovery.Boxes

open Complex

def Rep (ρ : ℝ) (z x : ℂ) := ‖x-z‖ ≤ ρ/16*‖z‖

structure Scale (s : ℝ) (x : ℂ) : Prop where
  pos : 0 < s
  lower : s ≤ max |x.re| |x.im|
  upper : max |x.re| |x.im| < 2*s

def Adjacent (h a b : ℝ) : Prop := |⌊a/h⌋ - ⌊b/h⌋| ≤ 1

def Neighbors (ρ t : ℝ) (x y : ℂ) : Prop :=
  Adjacent (64*ρ*t) x.re y.re ∧ Adjacent (64*ρ*t) x.im y.im

variable {ρ s t : ℝ} {x y z w : ℂ}

lemma Scale.bounds (hs : Scale s x) : s ≤ ‖x‖ ∧ ‖x‖ < 3*s := by
  exact ⟨hs.lower.trans (max_le (abs_re_le_norm _) (abs_im_le_norm _)),
    by linarith [components_peak x, hs.upper]⟩

lemma Rep.bounds (h : Rep ρ z x) (hr : ρ ≤ 1) :
    15/16*‖z‖ ≤ ‖x‖ ∧ ‖x‖ ≤ 17/16*‖z‖ := by
  unfold Rep at h
  have h1 := norm_sub_norm_le x z
  have h2 := norm_sub_norm_le z x
  rw [norm_sub_rev] at h2
  constructor <;> nlinarith [norm_nonneg z]

lemma Rep.level (hx : Rep ρ z x) (hy : Rep ρ z y)
    (hs : Scale s x) (ht : Scale t y) (hr : ρ ≤ 1) :
    s < 4*t := by
  linarith [(hx.bounds hr).2, (hy.bounds hr).1, hs.bounds.1, ht.bounds.2, ht.pos]

lemma consecutive {j k : ℕ} (u : ℝ) (hu : 0 < u)
    (hj : 2^j*u < 4*(2^k*u)) (hk : 2^k*u < 4*(2^j*u)) :
    j ≤ k+1 ∧ k ≤ j+1 := by
  have go {a b : ℕ} (h : 2^a*u < 4*(2^b*u)) : a ≤ b+1 := by
    by_contra! hlt
    have ha : (2:ℝ)^(b+2) ≤ 2^a := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add] at ha
    nlinarith [mul_le_mul_of_nonneg_right ha hu.le]
  exact ⟨go hj,go hk⟩


/-- Entry to the final conversion. The true chart root has magnitude
at least R₀, the position before rounding is at distance at most 2h,
and h=ρ R₀/256. The test on the larger component cannot decline. -/
theorem pass_peak {R₀ h : ℝ} (hr : ρ ≤ 1)
    (hR : 0 < R₀) (hz : R₀ ≤ ‖z‖) (hh : 256*h ≤ ρ*R₀)
    (hx : ‖x-z‖ ≤ 2*h) :
    R₀/4 < max |x.re| |x.im| ∧ ‖z‖ ≤ 2*‖x‖ := by
  have h := norm_sub_norm_le z x
  rw [norm_sub_rev] at h
  have h₀ := mul_le_mul_of_nonneg_right hr hR.le
  constructor <;> linarith [components_peak x]

/-- Conversion in the original orientation. The norm error after
flooring the two components is at most one h. -/
theorem direct {R₀ h : ℝ} (hr₀ : 0 < ρ)
    (hz : R₀ ≤ ‖z‖) (hh : 256*h ≤ ρ*R₀)
    (hx : ‖x-z‖ ≤ 2*h) (hy : ‖y-x‖ ≤ h) :
    Rep ρ z y := by
  unfold Rep
  have h := norm_sub_le_norm_sub_add_norm_sub y x z
  nlinarith [mul_le_mul_of_nonneg_left hz hr₀.le, norm_nonneg (y-x)]

theorem reciprocal {R₀ h : ℝ} (hr₀ : 0 < ρ) (hr : ρ ≤ 1)
    (hR : 0 < R₀) (hz : R₀ ≤ ‖z‖) (hi : R₀ ≤ ‖z⁻¹‖)
    (hh : 256*h ≤ ρ*R₀)
    (hx : ‖x-z‖ ≤ 2*h) (hy : ‖y-x⁻¹‖ ≤ h) :
    Rep ρ z⁻¹ y := by
  have h₀ := (pass_peak hr hR hz hh hx).2
  have hpx : 0 < ‖x‖ := by linarith
  have hx₀ := norm_pos_iff.mp hpx
  have hz₀ := norm_pos_iff.mp (hR.trans_le hz)
  have eq : ‖x⁻¹-z⁻¹‖ * ‖x‖ = ‖x-z‖ * ‖z⁻¹‖ := by
    rw [← norm_mul, ← norm_mul,
        show (x⁻¹-z⁻¹)*x = -((x-z)*z⁻¹) by field_simp; ring, norm_neg]
  have he : ‖x-z‖ ≤ ρ/64 * ‖x‖ := by
    nlinarith [mul_le_mul_of_nonneg_left (hz.trans h₀) hr₀.le]
  have he' : ‖x⁻¹-z⁻¹‖ ≤ ρ/64 * ‖z⁻¹‖ := by
    apply le_of_mul_le_mul_right _ hpx
    rw [eq, mul_right_comm]
    exact mul_le_mul_of_nonneg_right he (norm_nonneg _)
  unfold Rep
  have h := norm_sub_le_norm_sub_add_norm_sub y x⁻¹ z⁻¹
  nlinarith [mul_le_mul_of_nonneg_left hi hr₀.le, norm_nonneg (y-x⁻¹)]

/-- Link the slope-based separation exponent and the representative
grid. The arithmetic uses B = J+D+16 and m = B+A+8. -/
theorem grid (A J D : ℕ) :
    256 * (1/(2:ℝ)^(J+D+16+A+8)) = 1/(2:ℝ)^(J+D+16) * (1/(2:ℝ)^A) ∧
    1024 * (1/(2:ℝ)^(J+D+16)) < 1/(2:ℝ)^(J+D+3) := by
  constructor
  · simp only [pow_add]
    field_simp
    norm_num
  · simp only [pow_add]
    field_simp
    norm_num

lemma floor_close {a b h : ℝ} (hh : 0 < h) (hab : |a-b| < h) :
    Adjacent h a b := by
  have hab' : |a/h-b/h| < 1 := by
    rw [← sub_div, abs_div, abs_of_pos hh, div_lt_one hh]
    exact hab
  rw [abs_lt] at hab'
  have h₁ : (⌊a/h⌋:ℝ) - ⌊b/h⌋ < 2 := by
    linarith [Int.floor_le (a/h), Int.lt_floor_add_one (b/h)]
  have h₂ : (⌊b/h⌋:ℝ) - ⌊a/h⌋ < 2 := by
    linarith [Int.floor_le (b/h), Int.lt_floor_add_one (a/h)]
  have h₁' : ⌊a/h⌋ - ⌊b/h⌋ < 2 := by exact_mod_cast h₁
  have h₂' : ⌊b/h⌋ - ⌊a/h⌋ < 2 := by exact_mod_cast h₂
  unfold Adjacent
  rw [abs_le]
  omega

lemma Adjacent.distance {a b h : ℝ} (adj : Adjacent h a b) (hh : 0 < h) :
    |a-b| < 2*h := by
  unfold Adjacent at adj
  have h' : |(⌊a/h⌋:ℝ) - ⌊b/h⌋| ≤ 1 := by exact_mod_cast adj
  suffices |a/h-b/h| < 2 by
    rwa [← sub_div, abs_div, abs_of_pos hh, div_lt_iff₀ hh] at this
  rw [abs_le] at h'
  rw [abs_lt]
  constructor <;> linarith [Int.floor_le (a/h), Int.lt_floor_add_one (b/h),
      Int.floor_le (b/h), Int.lt_floor_add_one (a/h)]

/-- Any two descriptions of one root are found by a neighboring-key
probe. In particular an angular chart boundary cannot duplicate it. -/
theorem find_duplicate (hx : Rep ρ z x) (hy : Rep ρ z y)
    (hs : Scale s x) (ht : Scale t y) (hr₀ : 0 < ρ) (hr : ρ ≤ 1) :
    s < 4*t ∧ t < 4*s ∧ Neighbors ρ t x y := by
  refine ⟨hx.level hy hs ht hr, hy.level hx ht hs hr, ?_⟩
  have hz : ‖z‖ < 4*t := by linarith [ht.bounds.2, (hy.bounds hr).1, ht.pos]
  have hxy : ‖x-y‖ < 64*ρ*t := by
    have h := norm_sub_le_norm_sub_add_norm_sub x z y
    rw [norm_sub_rev z y] at h
    unfold Rep at hx hy
    nlinarith [mul_lt_mul_of_pos_left hz hr₀, mul_pos hr₀ ht.pos]
  have hpos : 0 < 64*ρ*t := by have := ht.pos; positivity
  constructor
  · apply floor_close hpos
    simpa using (abs_re_le_norm (x-y)).trans_lt hxy
  · apply floor_close hpos
    simpa using (abs_im_le_norm (x-y)).trans_lt hxy

/-- A matching key cannot suppress a different root. -/
theorem no_false_match (hx : Rep ρ z x) (hy : Rep ρ w y)
    (ht : Scale t y) (hr₀ : 0 < ρ) (hr : ρ ≤ 1)
    (hsep : z ≠ w → 1024*ρ*max ‖z‖ ‖w‖ < ‖z-w‖)
    (hit : Neighbors ρ t x y) : z = w := by
  have hpos : 0 < 64*ρ*t := by have := ht.pos; positivity
  have hxy : ‖x-y‖ < 256*ρ*t := by
    have h := norm_le_abs_re_add_abs_im (x-y)
    rw [sub_re, sub_im] at h
    linarith [hit.1.distance hpos,hit.2.distance hpos]
  let M := max ‖z‖ ‖w‖
  have hz : ‖z‖ ≤ M := le_max_left _ _
  have hw : ‖w‖ ≤ M := le_max_right _ _
  have hm : 0 ≤ M := (norm_nonneg _).trans hw
  have ht' : t ≤ 2*M := by linarith [ht.bounds.1,(hy.bounds hr).2]
  have h₁ := norm_sub_le_norm_sub_add_norm_sub z x w
  rw [norm_sub_rev z x] at h₁
  have h₂ := norm_sub_le_norm_sub_add_norm_sub x y w
  by_contra hne
  have h₃ : 1024*ρ*M < ‖z-w‖ := hsep hne
  unfold Rep at hx hy
  nlinarith [mul_le_mul_of_nonneg_left ht' hr₀.le, mul_nonneg hr₀.le hm,
      mul_le_mul_of_nonneg_left hz hr₀.le, mul_le_mul_of_nonneg_left hw hr₀.le]

end CertifiedRoots.DyadicRecovery.Boxes
