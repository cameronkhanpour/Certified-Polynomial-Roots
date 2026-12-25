import CertifiedRoots.DyadicRecovery.Terminal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Covering by dyadic rings and angular charts

The actual mesh is 8σ equally spaced directions, with inner and outer
radial offsets 3/(2σ) and 1/(2σ). All points have a chart with margin
at least 1/60 to the edge of the certified disk, independent of degree.
-/

namespace CertifiedRoots.DyadicRecovery.Cover

open Complex
noncomputable section

def direction (u : ℝ) := Complex.exp (↑u * I)

lemma chord (t r θ : ℝ) :
    ‖(t:ℂ)*direction θ-r‖^2 = (t-r)^2 + 2*t*r*(1-Real.cos θ) := by
  have he : direction θ = (Real.cos θ : ℂ) + Real.sin θ * I := by
    rw [direction, Complex.exp_mul_I, Complex.ofReal_sin, Complex.ofReal_cos]
  rw [he, Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, sub_im, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im,
    I_re, I_im]
  linear_combination t^2 * Real.sin_sq_add_cos_sq θ

lemma cost (θ : ℝ) : 2*(1-Real.cos θ) ≤ θ^2 := by
  have h := Real.cos_two_mul_eq_one_sub (θ/2)
  rw [show 2*(θ/2) = θ by ring] at h
  have hs : Real.sin (θ/2)^2 ≤ (θ/2)^2 := Real.sin_sq_le_sq
  rw [h]
  linarith

lemma polar (t r θ : ℝ) (_ht : 0 ≤ t) (ht' : t ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ‖(t:ℂ)*direction θ-r‖^2 ≤ (t-r)^2+θ^2 := by
  rw [chord,add_le_add_iff_left]
  have h : 0 ≤ 2*(1-Real.cos θ) := by linarith [Real.cos_le_one θ]
  have htr : t*r ≤ 1 := (mul_le_mul ht' hr' hr (by norm_num)).trans_eq (one_mul _)
  exact (show 2*t*r*(1-Real.cos θ) = t*r*(2*(1-Real.cos θ)) by ring).le.trans
    ((mul_le_of_le_one_left h htr).trans (cost θ))

lemma nearest (φ : ℝ) (m : ℕ) (hm : 0 < m) :
    ∃ u : ℝ, direction u ^ m = 1 ∧ |(m:ℝ)*(φ-u)| ≤ Real.pi := by
  let x := m*φ/(2*Real.pi)
  let j : ℤ := ⌊x + 1/2⌋
  let u := (j:ℝ)*(2*Real.pi)/m
  have hm₁ : (m:ℝ) ≠ 0 := by positivity
  have hm₂ : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have he : (m:ℂ)*(↑u*I) = (j:ℂ)*(2*Real.pi*I) := by
    unfold u
    push_cast
    field_simp
  refine ⟨u,?_,?_⟩
  · rw [direction,← Complex.exp_nat_mul,he,Complex.exp_int_mul_two_pi_mul_I]
  · have a : |x-j| ≤ 1/2 := by
      unfold j
      rw [abs_le]
      constructor <;> linarith [Int.floor_le (x+1/2),Int.lt_floor_add_one (x+1/2)]
    have eq : m*(φ-u) = 2*Real.pi*(x-j) := by
      unfold x u
      field_simp
    rw [eq,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    nlinarith [Real.pi_pos]

/-- The tighter rectangle used by both native and exact exclusion. -/
def Rectangle (v : ℂ) : Prop :=
  -27/50 ≤ v.re ∧ v.re ≤ 1/2 ∧ |v.im| ≤ 2/5

lemma rectangle {σ t r θ : ℝ} (hs : 2 ≤ σ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hd : |σ*(t-r)| ≤ 1/2) (hθ : |σ*θ| ≤ 3.15/8) :
    Rectangle (σ*((t:ℂ)*direction θ-r)) := by
  have hs' : 0 ≤ σ := by linarith
  have ht₂ : (σ*θ)^2 ≤ (3.15/8:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hθ 2
  have hp : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  have hm : 2*σ*θ^2 ≤ (σ*θ)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hc : σ*(1-Real.cos θ) ≤ 1/25 := by
    linarith [mul_le_mul_of_nonneg_left (cost θ) hs']
  have htr : 0 ≤ σ*t*(1-Real.cos θ) := by positivity
  have htup : σ*t*(1-Real.cos θ) ≤ 1/25 := by
    rw [mul_comm σ,mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) ht').trans hc
  have he : direction θ = (Real.cos θ : ℂ) + Real.sin θ * I := by
    rw [direction,Complex.exp_mul_I,Complex.ofReal_sin,Complex.ofReal_cos]
  rw [he,Rectangle]
  simp only [sub_re,sub_im,mul_re,mul_im,add_re,add_im,ofReal_re,ofReal_im,
    I_re,I_im,zero_mul,mul_zero,add_zero,sub_zero,mul_one,zero_add]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hd
  refine ⟨by linarith, by linarith, ?_⟩
  have hi : |Real.sin θ| ≤ |θ| := Real.abs_sin_le_abs
  rw [abs_mul,abs_mul,abs_of_nonneg hs',abs_of_nonneg ht]
  rw [abs_mul,abs_of_nonneg hs'] at hθ
  exact (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left
    (abs_nonneg _) ht').trans hi) hs').trans (by linarith)

theorem angular (z : ℂ) (σ : ℕ) (r : ℝ) (hs : 2 ≤ σ) (hz : ‖z‖ ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hd : |σ*(‖z‖-r)| ≤ 1/2) :
    ∃ ω v : ℂ, ω^(8*σ) = 1 ∧ z = ω*(r+v/σ) ∧ ‖v‖ < 13/20 ∧ Rectangle v := by
  obtain ⟨u,hw,hθ⟩ := nearest z.arg (8*σ) (by omega)
  let θ := z.arg-u
  let v := (σ:ℂ)*(‖z‖*direction θ-r)
  have hσ : (σ:ℂ) ≠ 0 := by exact_mod_cast (show σ ≠ 0 by omega)
  have hθ' : |(σ:ℝ)*θ| ≤ 3.15/8 := by
    push_cast at hθ
    rw [mul_assoc, abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)] at hθ
    unfold θ
    linarith [Real.pi_lt_d2]
  refine ⟨direction u,v,hw,?_,?_⟩
  · unfold v
    rw [mul_div_cancel_left₀ _ hσ,← add_sub_assoc,add_sub_cancel_left,mul_left_comm]
    have he : direction u * direction θ = direction z.arg := by
      unfold direction θ
      rw [← Complex.exp_add, ← add_mul, ← ofReal_add, ← add_sub_assoc,add_sub_cancel_left]
    rw [he, direction, Complex.norm_mul_exp_arg_mul_I]
  · refine ⟨?_,?_⟩
    · apply (show ‖v‖^2 < (13/20:ℝ)^2 → ‖v‖ < 13/20 by intro h; nlinarith)
      have hr₂ : (σ*(‖z‖-r))^2 ≤ (1/2:ℝ)^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
      have ht₂ : ((σ:ℝ)*θ)^2 ≤ (3.15/8:ℝ)^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hθ' 2
      have h : ‖v‖^2 ≤ (1/2:ℝ)^2 + (3.15/8:ℝ)^2 := by
        unfold v
        rw [norm_mul,Complex.norm_natCast,mul_pow]
        refine (mul_le_mul_of_nonneg_left (polar _ _ _ (norm_nonneg _) hz hr hr')
                   (sq_nonneg _)).trans ?_
        rw [mul_add,← mul_pow,← mul_pow]
        exact add_le_add hr₂ ht₂
      linarith
    · simpa [v] using rectangle (show 2 ≤ (σ:ℝ) by exact_mod_cast hs)
        (norm_nonneg z) hz hd hθ'

def regular (σ : ℕ) (t : ℝ) : Prop :=
  1 - 2/(σ:ℝ) ≤ t ∧ t ≤ 1 - 1/(σ:ℝ)

lemma dyadic {t : ℝ} (ht : 0 ≤ t) (k : ℕ) (hk : 0 < k)
    (he : t ≤ 1-1/(2:ℝ)^k) : ∃ i, 1 ≤ i ∧ i ≤ k ∧ regular (2^i) t := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : 0 < k ∧ t ≤ 1-1/(2:ℝ)^k
    · obtain ⟨i,hi,hi',hh⟩ := ih h.1 h.2
      exact ⟨i,hi,hi'.trans (by omega),hh⟩
    · refine ⟨k+1,by omega,le_rfl,?_⟩
      unfold regular
      push_cast
      refine ⟨?_,he⟩
      have e : 2/(2:ℝ)^(k+1) = 1/(2:ℝ)^k := by rw [pow_succ]; field_simp
      rw [e]
      rcases k with _|k
      · simpa using ht
      · exact le_of_not_ge fun ht => h ⟨by omega,ht⟩

/-- Ring type false uses the interior offset. The outer offset is only
needed at the largest scale. The additional 1/60 is the Cauchy margin. -/
theorem ring_cover (z : ℂ) (hz : ‖z‖ ≤ 1) (k : ℕ) (hk : 0 < k) :
    ∃ (i : ℕ) (outer : Bool) (ω v : ℂ),
      1 ≤ i ∧ i ≤ k ∧ (outer = true → i = k) ∧ ω^(8*2^i) = 1 ∧
      z = ω*(↑(1-(if outer then 1 else 3)/(2*(2:ℝ)^i)) + v/(2:ℂ)^i) ∧
      ‖v‖+1/60 ≤ 2/3 ∧ Rectangle v := by
  by_cases h : ‖z‖ ≤ 1-1/(2:ℝ)^k
  · obtain ⟨i,hi,hi',hr⟩ := dyadic (norm_nonneg _) k hk h
    have h2 : 2 ≤ (2:ℝ)^i := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi
    have hp : 0 < (2:ℝ)^i := by positivity
    let r : ℝ := 1-3/(2*2^i)
    have hl : 0 ≤ r := by
      unfold r
      rw [sub_nonneg,div_le_iff₀ (by positivity)]
      linarith
    have hu : r ≤ 1 := sub_le_self _ (by positivity)
    have hv : |↑(2^i : ℕ)*(‖z‖-r)| ≤ 1/2 := by
      unfold r
      unfold regular at hr
      push_cast at hr ⊢
      rw [abs_le]
      obtain ⟨h₁,h₂⟩ := hr
      rw [sub_le_comm,le_div_iff₀ hp] at h₁
      rw [le_sub_comm,div_le_iff₀ hp] at h₂
      have eq : (2:ℝ)^i*(‖z‖-(1-3/(2*2^i))) = 2^i*(‖z‖-1)+3/2 := by
        field_simp
        ring
      rw [eq]
      constructor <;> linarith
    obtain ⟨ω,v,hω,he,hv,hrc⟩ := angular _ _ _ (by exact_mod_cast h2) hz hl hu hv
    refine ⟨i,false,ω,v,hi,hi',by simp,hω,?_,by linarith,hrc⟩
    push_cast at he
    exact he
  · have hp : 0 < (2:ℝ)^k := by positivity
    let r : ℝ := 1-1/(2*2^k)
    have h2 : 2 ≤ (2:ℝ)^k := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
    have hl : 0 ≤ r := by
      unfold r
      rw [sub_nonneg,div_le_iff₀ (by positivity)]
      linarith
    have hu : r ≤ 1 := sub_le_self _ (by positivity)
    have hv : |↑(2^k : ℕ)*(‖z‖-r)| ≤ 1/2 := by
      unfold r
      push_cast
      have hh := le_of_not_ge h
      rw [sub_le_comm,le_div_iff₀ hp] at hh
      have eq : (2:ℝ)^k*(‖z‖-(1-1/(2*2^k))) = 2^k*(‖z‖-1)+1/2 := by
        field_simp
        ring
      rw [eq, abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_right hz hp.le]
    obtain ⟨ω,v,hω,he,hv,hrc⟩ := angular _ _ _ (by exact_mod_cast h2) hz hl hu hv
    refine ⟨k,true,ω,v,hk,le_rfl,fun _ => rfl,hω,?_,by linarith,hrc⟩
    push_cast at he
    exact he

end
end CertifiedRoots.DyadicRecovery.Cover
