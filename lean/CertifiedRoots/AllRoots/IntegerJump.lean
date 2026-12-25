import CertifiedRoots.AllRoots.IntegerProduct
import CertifiedRoots.AllRoots.JumpKernel

/-! Realize a dyadic translation by one signed Gaussian product and
componentwise Euclidean division, including negative numerators. -/
noncomputable section
namespace CertifiedRoots.AllRoots.IntegerProduct
open Polynomial Finset DyadicRecovery DyadicRecovery.Screen Grid Traversal
variable {D m j i : ℕ} {p : ℂ[X]} {x : ℂ}

def divide (z : ℤ × ℤ) (b : ℕ) := embed (z.1/(b:ℤ),z.2/(b:ℤ))

lemma divide_floor (z : ℤ × ℤ) (b : ℕ) :
    divide z b = floorC (embed z / (b:ℂ)) := by
  rw [←Complex.ofReal_natCast]
  apply Complex.ext <;>
    simp [divide,embed,floorC,Int.floor_div_natCast]

def scale (D j i : ℕ) := i.factorial*D.factorial*2^((j+7)*D+j*i)
def numerator (x : ℂ) (j : ℕ) := x*2^(j+7)

lemma left_exact (h : Whole p) (D : ℕ) :
    ∀ i ≤ D, Exact (Jump.left D p.coeff i) :=
  fun _ _ => (Exact.nat _).mul (h _)

lemma right_exact (h : Exact x) (D j : ℕ) :
    ∀ i ≤ D, Exact (Jump.right D j x i) := by
  have two : Exact (2:ℂ) := by simpa using Exact.nat 2
  exact fun i _ => ((Exact.nat _).mul (h.pow i)).mul (two.pow _)

def coefficient (p : ℂ[X]) (D j : ℕ) (x : ℂ) (i : ℕ) :=
  if i ≤ D then
    divide (product D (Jump.left D p.coeff) (Jump.right D j (numerator x j)) (D-i))
      (scale D j i)
  else 0

lemma coefficient_eq (h : Whole p) (hd : p.natDegree ≤ D)
    (hx : Exact (numerator x j)) (i : ℕ) :
    coefficient p D j x i = floorC ((shifted p x (side j)).coeff i) := by
  unfold coefficient
  split
  case isTrue hi =>
    rw [divide_floor,correct (left_exact h D) (right_exact hx D j) (by omega),
      show (scale D j i:ℂ) = Jump.divisor D j i by simp [scale,Jump.divisor],
      Jump.translate hi,jet_coeff hd _ _ hi]
    rw [numerator,mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num))]
    rfl
  case isFalse hi =>
    rw [coeff_eq_zero_of_natDegree_lt ((shifted_degree hd ..).trans_lt (lt_of_not_ge hi))]
    apply Complex.ext <;> simp [floorC]

def translate (p : ℂ[X]) (D j : ℕ) (x : ℂ) (m : ℕ) :=
  model (coefficient p D j x) m

theorem translate_eq (h : Whole p) (hd : p.natDegree ≤ D)
    (hx : Exact (numerator x j)) (m : ℕ) :
    translate p D j x m = floorRow (shifted p x (side j)) m :=
  congrArg (fun f => model f m) (funext (coefficient_eq h hd hx))

lemma floor_whole (p : ℂ[X]) (m : ℕ) : Whole (floorRow p m) := by
  intro i
  rw [floorRow,Grid.coeff_model]
  split
  · exact ⟨(⌊(p.coeff i).re⌋,⌊(p.coeff i).im⌋),rfl⟩
  · exact Exact.zero

lemma prefix_whole (h : Whole p) (m : ℕ) : Whole (prefixRow p m) := by
  intro i
  rw [coeff_prefix]
  split
  · exact h _
  · exact Exact.zero

lemma delta_exact (x y : Bool) : Exact (numerator (delta x y) 1) := by
  refine ⟨(if x then 1 else -1,if y then 1 else -1),?_⟩
  cases x <;> cases y <;> apply Complex.ext <;>
    norm_num [embed,numerator,delta,Trace.offset]

lemma step_exact (hx : Exact (numerator x j)) (u v : Bool) :
    Exact (numerator (x+(side j:ℂ)*delta u v) (j+1)) := by
  have e : numerator (x+(side j:ℂ)*delta u v) (j+1) =
      2*numerator x j + numerator (delta u v) 1 := by
    simp only [numerator,side,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_pow,Complex.ofReal_ofNat,pow_add]
    field_simp
  rw [e]
  exact ((show Exact (2:ℂ) by simpa using Exact.nat 2).mul hx).add (delta_exact ..)

end CertifiedRoots.AllRoots.IntegerProduct
