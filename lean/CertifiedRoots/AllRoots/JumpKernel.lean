import CertifiedRoots.DyadicRecovery.Convolution
import CertifiedRoots.DyadicRecovery.Taylor

/-! The factorial translation formula. Reversing the left row makes
all the translated coefficients accessible in one ordinary product. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Jump
open Polynomial Finset DyadicRecovery

def left (D : ℕ) (u : ℕ → ℂ) (k : ℕ) := ((D-k).factorial:ℂ) * u (D-k)

def right (D j : ℕ) (x : ℂ) (k : ℕ) :=
  (↑(D.factorial/k.factorial):ℂ) * x^k * 2^((j+7)*(D-k))

def divisor (D j i : ℕ) := (i.factorial:ℂ) * D.factorial * 2^((j+7)*D+j*i)

lemma factorial {D i k : ℕ} (hk : k ≤ D) :
    ((i+k).factorial:ℂ) * (↑(D.factorial/k.factorial):ℂ) =
      ((i+k).choose i:ℂ) * i.factorial * D.factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (show i ≤ i+k by omega)
  rw [Nat.add_sub_cancel_left] at h
  have t : (i+k).factorial * (D.factorial/k.factorial) =
      (i+k).choose i * i.factorial * D.factorial := by
    rw [←h,mul_assoc, Nat.mul_div_cancel' (Nat.factorial_dvd_factorial hk)]
  exact_mod_cast t

lemma term (D j i k : ℕ) (hk : i+k ≤ D) (u : ℕ → ℂ) (x : ℂ) :
    left D u (D-i-k) * right D j x k / divisor D j i =
      u (i+k)*(((↑(1/(2:ℝ)^j):ℂ)^i) * (x/2^(j+7))^(i+k-i) * ((i+k).choose i:ℂ)) := by
  rw [left,right,divisor,show D-(D-i-k) = i+k by omega,Nat.add_sub_cancel_left]
  push_cast
  rw [div_pow,div_pow,one_pow,←pow_mul,←pow_mul]
  have eq : (2:ℂ)^((j+7)*D+j*i) =
      2^((j+7)*(D-k)) * (2^((j+7)*k)*2^(j*i)) := by
    rw [←pow_add,←pow_add,←add_assoc,←Nat.mul_add,Nat.sub_add_cancel (by omega)]
  have nz : (i.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have nd : (D.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [eq]
  field_simp
  linear_combination (u (i+k)*x^k) * factorial (i:=i) (show k ≤ D by omega)

/-- In the j-level translation the center is x/2^(j+7) and the new
radius is 2^(-j). All numerator entries use integer operations. -/
theorem translate {D i : ℕ} (hi : i ≤ D) (j : ℕ) (u : ℕ → ℂ) (x : ℂ) :
    (model (left D u) D * model (right D j x) D).coeff (D-i) / divisor D j i =
      jet u D (x/2^(j+7)) (1/(2:ℝ)^j) i := by
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (model (left D u) D).coeff a * (model (right D j x) D).coeff b),
    ←sum_range_reflect,jet]
  rw [show D+1 = i+(D-i+1) by omega,sum_range_add]
  rw [sum_eq_zero (s:=range i) (by
    intro k hk
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp hk)]),zero_add,Finset.sum_div]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [show D-i+1-1-k = D-i-k by omega,show D-i-(D-i-k) = k by omega,
    Graeffe.model_coeff _ (mem_range.mpr (by omega)),
    Graeffe.model_coeff _ (mem_range.mpr (by omega))]
  exact term D j i k (by omega) u x

end CertifiedRoots.AllRoots.Jump
