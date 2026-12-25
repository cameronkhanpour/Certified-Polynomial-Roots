import CertifiedRoots.DyadicRecovery.Perturb
import CertifiedRoots.DyadicRecovery.Plan

/-!
# Preservation of the first selection

The second step includes the coefficient spread and the binary length
of the degree. They pay for the ratio of the endpoints and for the
derivative of the degree-n monomial, respectively. The reverse
orientation has no further change. All parameters use the same grid.
-/

namespace CertifiedRoots.DyadicRecovery.Endpoint

open Polynomial Finset

noncomputable section

variable (a : Plan.Input) (g : ℕ)

def step (b : Bool) : ℕ := if b then a.high g else a.b+3+g
def delta (b : Bool) (i : ℤ) : ℝ := (i:ℝ) * (1/2^step a g b)

def valid (g : ℕ) (i : ℤ) : Prop := (2:ℤ)^(g-1) < i ∧ i ≤ 2^g

variable {g} {i j : ℤ}

lemma interval (hi : valid g i) (b : Bool) :
    0 ≤ delta a g b i ∧ delta a g b i ≤ 1/(2:ℝ)^(step a g b-g) := by
  have h₀ : 0 < (i:ℝ) := by
    exact_mod_cast lt_trans (by positivity : (0:ℤ) < 2^(g-1)) hi.1
  have h₁ : (i:ℝ) ≤ (2:ℝ)^g := by exact_mod_cast hi.2
  have hg : g ≤ step a g b := by unfold step Plan.Input.high; split <;> omega
  refine ⟨by unfold delta; positivity, ?_⟩
  calc
    _ ≤ (2:ℝ)^g * (1/2^step a g b) := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = _ := by rw [pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) hg]; field_simp

lemma perturbed (hi : valid g i) (hj : valid g j) (k : ℕ) :
    0 ≤ shift a.n (delta a g false i) (delta a g true j) k ∧
    shift a.n (delta a g false i) (delta a g true j) k ≤ 1/(2:ℝ)^(a.b+3) := by
  have h (b : Bool) (l : ℤ) (hl : valid g l) : delta a g b l ≤ 1/(2:ℝ)^(a.b+3) := by
    have he : a.b+3 ≤ step a g b-g := by unfold step Plan.Input.high; split <;> omega
    exact (interval a hl b).2.trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) he))
  unfold shift
  split
  · exact ⟨(interval a hi false).1,h false i hi⟩
  · split
    · exact ⟨(interval a hj true).1,h true j hj⟩
    · exact ⟨le_rfl,by positivity⟩

lemma loss (g : ℕ) (b : Bool) :
    step a g b + a.loss g + 9 ≤ a.J g := by
  unfold step Plan.Input.J Plan.Input.high
  split <;> omega

def margin (b : Bool) (g : ℕ) : ℝ :=
  1/(2:ℝ)^(step a g b + a.loss g + 9 + 6)

variable {p : ℂ[X]}

/-- Budget enough for both the value and the first derivative.
The two terms that depend on the input are fully paid for before
subdivision begins. -/
lemma late_size (hj : valid g j) (b : Bool)
    (h : ‖p.coeff a.n / p.coeff 0‖ ≤ (2:ℝ)^a.τ) :
    ‖later p a.n (delta a g true j) b‖ * (a.n : ℝ) ≤ margin a b g := by
  cases b with
  | true =>
    rw [later,ite_eq_left rfl,norm_zero,zero_mul]
    unfold margin
    positivity
  | false =>
    obtain ⟨h₀,h₁⟩ := interval a hj true
    have hn : (a.n:ℝ) ≤ (2:ℝ)^a.n.size := by exact_mod_cast (Nat.lt_size_self a.n).le
    have hk : step a g true-g =
        (step a g false+a.loss g+9+6)+a.τ+a.n.size := by
      simp only [step,Plan.Input.high,ite_true,Bool.false_eq_true,ite_false]
      omega
    simp only [later,Bool.false_eq_true,ite_false,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg h₀]
    calc
      _ ≤ (1/(2:ℝ)^(step a g true-g) * 2^a.τ) * (2:ℝ)^a.n.size :=
        mul_le_mul (mul_le_mul h₁ h (norm_nonneg _) (by positivity)) hn
          (by positivity) (by positivity)
      _ = _ := by rw [hk,pow_add,pow_add]; unfold margin; field_simp

lemma monomial {n : ℕ} {w x : ℂ} (hn : 0 < n) (hx : ‖x‖ ≤ 1) :
    ‖(C w * X^n).eval x‖ ≤ ‖w‖ * (n:ℝ) ∧
    ‖(derivative (C w * X^n)).eval x‖ ≤ ‖w‖ * (n:ℝ) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · rw [eval_mul,eval_C,eval_pow,eval_X,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left ((pow_le_one₀ (norm_nonneg _) hx).trans h) (norm_nonneg _)
  · rw [derivative_C_mul,derivative_X_pow]
    simp only [eval_mul,eval_C,eval_pow,eval_X,norm_mul,norm_pow,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hx)) (norm_nonneg _)

/-- These are both local hypotheses needed to protect the first
selector. The index k here is the one selected for this orientation. -/
theorem preserved (hj : valid g j) (i : ℤ) (b : Bool)
    (h0 : p.coeff 0 ≠ 0) (h1 : p.coeff a.n ≠ 0)
    (h : ‖p.coeff a.n / p.coeff 0‖ ≤ (2:ℝ)^a.τ)
    {c σ r : ℂ} (hs : ‖σ‖ ≤ 1) (hr : ‖c+σ*r‖ ≤ 1) :
    let s := delta a g false i
    let t := delta a g true j
    let U := C c + C σ * X
    let f := (first p a.n s b).comp U
    let P := (model (row p a.n s t b) a.n).comp U
    let k := if b then j else i
    ‖f.eval r + (↑(delta a g b k) : ℂ) - P.eval r‖ ≤ margin a b g ∧
    ‖(derivative f).eval r - (derivative P).eval r‖ ≤ margin a b g := by
  intro s t U f P k
  let H := C (later p a.n t b) * X^a.n
  have H₁ : P = f + C (delta a g b k : ℂ) + H.comp U := by
    unfold P f H
    rw [change a.positive h0 h1,add_comp,add_comp,C_comp]
    have hx : chosen s t b = delta a g b k := by cases b <;> rfl
    rw [hx]
  obtain ⟨hA,hB⟩ := monomial (w:=later p a.n t b) a.positive hr
  have hm := late_size a hj b h
  have cancel (x y : ℂ) : x - (x+y) = -y := by abel
  rw [H₁]
  constructor
  · rw [eval_add,eval_add,eval_C,cancel,norm_neg,eval_comp]
    simp only [U,eval_add,eval_C,eval_mul,eval_X]
    exact hA.trans hm
  · rw [derivative_add,derivative_add,derivative_C,add_zero,eval_add,cancel,norm_neg]
    exact (Oriented.chart_slope hs).trans (hB.trans hm)

end
end CertifiedRoots.DyadicRecovery.Endpoint
