import CertifiedRoots.DyadicRecovery.Orientation
import CertifiedRoots.DyadicRecovery.Convolution
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The two exact endpoint perturbations

Build the polynomial with its original leading coefficient and both
normalized coefficient rows used by the selector. The reversal uses
the original leading coefficient as divisor, even after the change.
All identities are for nonzero evaluation points, without assumptions
on simplicity, separation or conditioning.
-/

namespace CertifiedRoots.DyadicRecovery.Endpoint

open Finset Polynomial Oriented
open Graeffe (model_coeff model_degree)

noncomputable section

def shift (n : ℕ) (s t : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then s else if k = n then t else 0

def scaled (p : ℂ[X]) (n : ℕ) (s t : ℝ) (j : ℕ) : ℂ :=
  ((1+shift n s t j : ℝ) : ℂ) * p.coeff j

def output (p : ℂ[X]) (n : ℕ) (s t : ℝ) : ℂ[X] :=
  model (fun j => scaled p n s t j / (↑(1+t : ℝ) : ℂ)) n

def index (b : Bool) (n j : ℕ) := if b then n-j else j

def row (p : ℂ[X]) (n : ℕ) (s t : ℝ) (b : Bool) (j : ℕ) : ℂ :=
  scaled p n s t (index b n j) / p.coeff (index b n 0)

def multiplier (p : ℂ[X]) (n : ℕ) (t : ℝ) (b : Bool) : ℂ[X] :=
  C ((↑(1+t : ℝ) : ℂ) / p.coeff (index b n 0)) * X^(if b then n else 0)

variable {n : ℕ} {s t : ℝ} {p : ℂ[X]}

lemma coeff_output (hn : 0 < n) (j : ℕ) (hj : j ≤ n) :
    (output p n s t).coeff j =
       (↑((1+shift n s t j)/(1+shift n s t n) : ℝ) : ℂ)*p.coeff j := by
  have he : shift n s t n = t := by simp [shift,hn.ne']
  rw [output,model_coeff _ (mem_range.mpr (Nat.lt_succ_of_le hj)),he,Complex.ofReal_div,scaled]
  ring

theorem full_degree (hn : 0 < n) (hp : p.coeff n ≠ 0) (ht : 0 ≤ t) :
    (output p n s t).natDegree = n := by
  refine le_antisymm (model_degree _ _) ?_
  apply le_natDegree_of_ne_zero
  have h : 1+shift n s t n ≠ 0 := by
    rw [show shift n s t n = t by simp [shift,hn.ne']]
    linarith
  simpa [coeff_output hn n le_rfl,div_self h] using hp

/-- A Link with the actual reversed coefficient order. -/
theorem identity (ht : 0 ≤ t) (p : ℂ[X]) (n : ℕ) (s : ℝ) (b : Bool) :
    Links (output p n s t) (multiplier p n t b) (model (row p n s t b) n) b := by
  intro x hx
  have h : (↑(1+t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  rw [multiplier,eval_mul,eval_C,eval_pow,eval_X,output,eval_model,eval_model,Finset.mul_sum]
  cases b with
  | false =>
    apply sum_congr rfl
    intro j _
    simp only [row,index,point,Bool.false_eq_true,ite_false,pow_zero,mul_one]
    simp only [div_eq_mul_inv]
    calc
      _ = (↑(1+t : ℝ) : ℂ)*(↑(1+t : ℝ) : ℂ)⁻¹ *
          (scaled p n s t j*(p.coeff 0)⁻¹*x^j) := by rw [mul_inv_cancel₀ h,one_mul]
      _ = _ := by ring
  | true =>
    rw [← sum_range_reflect (fun j => ((↑(1+t : ℝ) : ℂ) /
      p.coeff (index true n 0) * x^(if true then n else 0)) *
      (scaled p n s t j / ↑(1+t : ℝ) * (point true x)^j)) (n+1)]
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
    have hx' : x^n*(x⁻¹)^(n-j) = x^j := by
      conv_lhs => lhs; rw [← Nat.add_sub_of_le hj',pow_add]
      rw [inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hx),mul_one]
    simp only [row,index,point,ite_true,Nat.add_sub_cancel]
    simp only [div_eq_mul_inv]
    calc
      _ = ((↑(1+t : ℝ) : ℂ)*(↑(1+t : ℝ) : ℂ)⁻¹) *
          (scaled p n s t (n-j)*(p.coeff (n-0))⁻¹*(x^n*(x⁻¹)^(n-j))) := by
            rw [hx',mul_inv_cancel₀ h,one_mul]
      _ = _ := by ring

/-- In either row the selected change is exactly additive. Only
the inner orientation has a pending change after selection. -/
def first (p : ℂ[X]) (n : ℕ) (s : ℝ) (b : Bool) : ℂ[X] :=
  model (row p n (if b then s else 0) 0 b) n

def chosen (s t : ℝ) (b : Bool) : ℝ := if b then t else s

def later (p : ℂ[X]) (n : ℕ) (t : ℝ) (b : Bool) : ℂ :=
  if b then 0 else (t:ℂ)*(p.coeff n / p.coeff 0)

lemma row_change (hn : 0 < n) (h0 : p.coeff 0 ≠ 0) (h1 : p.coeff n ≠ 0)
    (s t : ℝ) (b : Bool) (j : ℕ) (hj : j ≤ n) :
    row p n s t b j = row p n (if b then s else 0) 0 b j +
       (if j=0 then (chosen s t b : ℂ) else 0) +
       (if j=n then later p n t b else 0) := by
  cases b
  · by_cases z : j=0
    · subst j
      simp [row,scaled,shift,chosen,index,hn.ne,add_mul,add_div,h0]
    · by_cases h : j=n
      · subst j
        simp [row,scaled,shift,index,later,hn.ne']
        ring
      · simp [row,scaled,shift,index,z,h]
  · by_cases z : j=0
    · subst j
      simp [row,scaled,shift,chosen,index,hn.ne',hn.ne,add_mul,add_div,h1]
    · by_cases h : j=n
      · subst j
        simp [row,index,later,scaled,shift,hn.ne']
      · have h₀ : n-j ≠ 0 := by omega
        have h₁ : n-j ≠ n := by omega
        simp [row,index,scaled,shift,h₀,h₁,h,z]

lemma change (hn : 0 < n) (h0 : p.coeff 0 ≠ 0) (h1 : p.coeff n ≠ 0)
    (s t : ℝ) (b : Bool) :
    model (row p n s t b) n =
      first p n s b + C (chosen s t b : ℂ) + C (later p n t b)*X^n := by
  apply Polynomial.funext
  intro x
  rw [eval_model,eval_add,eval_add,first,eval_model,eval_C,eval_mul,eval_C,eval_pow,eval_X]
  have he (j : ℕ) (hj : j ∈ range (n+1)) :=
    row_change hn h0 h1 s t b j (Nat.le_of_lt_succ (mem_range.mp hj))
  trans ∑ j ∈ range (n+1),
    (row p n (if b then s else 0) 0 b j +
     (if j=0 then (chosen s t b : ℂ) else 0) +
     (if j=n then later p n t b else 0))*x^j
  · apply sum_congr rfl
    intro j hj
    rw [he j hj]
  · simp [add_mul,Finset.sum_add_distrib,ite_mul,Finset.sum_ite_eq',mem_range]

end
end CertifiedRoots.DyadicRecovery.Endpoint
