import CertifiedRoots.DyadicRecovery.Index
import CertifiedRoots.DyadicRecovery.Orientation
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Constructing a representative from a chart disk

Use the bounds on normalized coefficients in both orientations. The
grid used for the center can be finer than the stored direction grid.
The last mesh applies to either the center or its reciprocal, and
rounds both components down independently.
-/

namespace CertifiedRoots.DyadicRecovery.Conversion

open Finset Polynomial Complex Boxes Oriented
noncomputable section

variable {n T τ : ℕ} {v z x y w : ℂ} {h δ ρ R : ℝ}

/-- This bound applies even to an accepted witness outside the unit
disk in the orientation where it was detected. -/
theorem lower (a : ℕ → ℂ) (hT : n < 2^T) (h0 : 1 ≤ ‖a 0‖)
    (ha : ∀ i ≤ n, ‖a i‖ ≤ 2^τ) (hz : (model a n).eval z = 0) :
    1/(2:ℝ)^(τ+T+2) ≤ ‖z‖ := by
  by_contra! h
  let r := 1/(2:ℝ)^(τ+T+2)
  have hr : r ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have h₁ : ‖z‖ ≤ 1 := h.le.trans hr
  have hsmall : ‖∑ i ∈ range n, a (i+1)*z^(i+1)‖ ≤ 1/4 := by
    refine (norm_sum_le ..).trans ?_
    calc
      _ ≤ ∑ _i ∈ range n, (2:ℝ)^τ*r := by
        refine sum_le_sum fun i hi => ?_
        rw [norm_mul,norm_pow,pow_succ]
        exact mul_le_mul (ha _ (mem_range.mp hi)) ((mul_le_of_le_one_left
          (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h₁)).trans h.le)
          (by positivity) (by positivity)
      _ ≤ _ := by
        rw [sum_const,card_range,nsmul_eq_mul]
        have hm : (n:ℝ) ≤ 2^T := by exact_mod_cast hT.le
        apply (mul_le_mul_of_nonneg_right hm (by unfold r; positivity :
          0 ≤ (2:ℝ)^τ*r)).trans_eq
        unfold r
        rw [pow_add,pow_add]
        field_simp
        ring
  rw [eval_model,sum_range_succ',pow_zero,mul_one] at hz
  rw [eq_neg_of_add_eq_zero_left hz,norm_neg] at hsmall
  linarith

def down (δ : ℝ) (x : ℂ) : ℂ :=
  ⟨δ*⌊x.re/δ⌋,δ*⌊x.im/δ⌋⟩

lemma floor_error (hδ : 0 < δ) (x : ℂ) : ‖down δ x-x‖ ≤ 2*δ := by
  have h (t : ℝ) : |δ*⌊t/δ⌋-t| ≤ δ := by
    have ha := (le_div_iff₀ hδ).mp (Int.floor_le (t/δ))
    have hb := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (t/δ))
    rw [abs_le]
    constructor <;> linarith
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [sub_re,sub_im,two_mul]
  exact add_le_add (h x.re) (h x.im)

/-- Includes an allowance for flooring the proposed internal center
after converting a Newton shift out of square coordinates. -/
lemma map_error {r μ ω u : ℂ} {δ₁ : ℝ}
    (_hh : 0 < h) (hh' : h ≤ 1) (he : 0 < δ) (he' : 64*δ ≤ h)
    (_hf : 0 ≤ δ₁) (hf' : δ₁ ≤ δ) (hv : ‖v‖ ≤ 2)
    (hw : ‖w-v‖ ≤ h+2*δ₁) (hr : ‖r‖ ≤ 1) (hμ : ‖μ‖ ≤ 1)
    (hω : ‖ω‖ = 1) (hu : ‖u-ω‖ ≤ 4*δ)
    (hx : ‖x-u*(r+μ*w)‖ ≤ 2*δ₁) :
    ‖x-ω*(r+μ*v)‖ ≤ 2*h := by
  have hw' : ‖w‖ ≤ 4 := by linarith [norm_sub_norm_le w v]
  have hc : ‖r+μ*w‖ ≤ 5 := by
    apply (norm_add_le ..).trans
    rw [norm_mul]
    linarith [mul_le_of_le_one_left (norm_nonneg w) hμ]
  have hb : ‖(u-ω)*(r+μ*w)‖ ≤ 4*δ*5 := by
    rw [norm_mul]
    exact mul_le_mul hu hc (norm_nonneg _) (by positivity)
  have ha : ‖ω*μ*(w-v)‖ ≤ h+2*δ₁ := by
    rw [norm_mul,norm_mul,hω,one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hμ).trans hw
  rw [show x-ω*(r+μ*v) = (x-u*(r+μ*w))+(u-ω)*(r+μ*w)+ω*μ*(w-v) by ring]
  exact (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add hx hb))
    ha).trans (by linarith))

lemma scale_of_rep (hρ : ρ ≤ 1) (_hr : 0 < R) (hz : R ≤ ‖z‖)
    (hδ : 0 < δ) (hs : 256*δ ≤ R) (hy : Rep ρ z y) :
    ∃ k : ℕ, Scale (2^k*δ) y := by
  have h₀ : 1 ≤ max |y.re| |y.im|/δ := by
    rw [one_le_div hδ]
    linarith [(hy.bounds hρ).1,components_peak y]
  obtain ⟨k,hk,hl⟩ := exists_nat_pow_near h₀ (by norm_num : (1:ℝ) < 2)
  refine ⟨k,by positivity,(le_div_iff₀ hδ).mp hk,?_⟩
  rw [pow_succ,div_lt_iff₀ hδ] at hl
  linarith

/-- A valid oriented position x passes the cutoff. After inversion
when requested, the actual floors produce an entry of the proved
type used for the deduplication and output theorems. -/
theorem store {q : ℂ[X]} (b : Bool) (hq : q.IsRoot (point b z))
    (hp : 0 < ρ) (hρ : ρ ≤ 1) (hr : 0 < R) (hz : R ≤ ‖z‖)
    (hi : R ≤ ‖z⁻¹‖) (hh : 256*h ≤ ρ*R) (hx : ‖x-z‖ ≤ 2*h)
    (hδ : 0 < δ) (he : 256*δ ≤ h) :
    R/4 < max |x.re| |x.im| ∧ ∃ a : Entry q ρ δ,
      a.z = point b z ∧ a.x = down δ (point b x) := by
  refine ⟨(pass_peak hρ hr hz hh hx).1,?_⟩
  have hy : ‖down δ (point b x)-point b x‖ ≤ h :=
    (floor_error hδ _).trans (by linarith)
  have rep : Rep ρ (point b z) (down δ (point b x)) := by
    cases b
    · exact direct hp hz hh hx hy
    · exact reciprocal hp hρ hr hz hi hh hx hy
  have hm : 256*δ ≤ R := by linarith [mul_le_of_le_one_left hr.le hρ]
  have hb : R ≤ ‖point b z‖ := by cases b <;> [exact hz;exact hi]
  obtain ⟨k,hs⟩ := scale_of_rep hρ hr hb hδ hm rep
  exact ⟨⟨_,_,k,hq,rep,hs⟩,rfl,rfl⟩

end
end CertifiedRoots.DyadicRecovery.Conversion
