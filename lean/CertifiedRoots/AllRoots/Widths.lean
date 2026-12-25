import CertifiedRoots.AllRoots.IntegerProduct

/-! Bit lengths of the signed operands and of the actual transform
modulus. The power-of-two padding is accounted for, including D = 0. -/
noncomputable section
namespace CertifiedRoots.AllRoots.IntegerProduct
open Polynomial Finset DyadicRecovery
variable {D b c : ℕ} {x y : ℕ → ℂ}

def Bounded (D b : ℕ) (x : ℕ → ℂ) := ∀ i ≤ D, components (x i) ≤ 2^b

lemma Bounded.weaken (h : Bounded D b x) (le : b ≤ c) : Bounded D c x :=
  fun i hi => (h i hi).trans (pow_le_pow_right₀ (by norm_num) le)

lemma floor_size {t : ℝ} (h : |t| ≤ 2^b) : ⌊t⌋.natAbs.size ≤ b+2 := by
  apply Nat.size_le.mpr
  have e : (↑⌊t⌋.natAbs:ℝ) = |(⌊t⌋:ℝ)| := by
    rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have a : (↑⌊t⌋.natAbs:ℝ) < 2^(b+2) := by
    rw [e,pow_add,abs_lt]
    have one := one_le_pow₀ (n:=b) (by norm_num : (1:ℝ) ≤ 2)
    constructor <;> linarith [Int.floor_le t,Int.lt_floor_add_one t,(abs_le.mp h).1,(abs_le.mp h).2]
  exact_mod_cast a

lemma Bounded.bits_le (h : Bounded D b x) : bits D x ≤ b+2 := by
  apply max_le
  · exact Finset.sup_le fun i hi => floor_size ((le_add_of_nonneg_right (abs_nonneg _)).trans
      (h i (Nat.le_of_lt_succ (mem_range.mp hi))))
  · exact Finset.sup_le fun i hi => floor_size ((le_add_of_nonneg_left (abs_nonneg _)).trans
      (h i (Nat.le_of_lt_succ (mem_range.mp hi))))

lemma padding_size (D : ℕ) : 2^D.size ≤ 2*(D+1) := by
  by_cases h : D.size = 0
  · rw [h,pow_zero]; omega
  have a := Nat.lt_size.mp (by omega : D.size-1 < D.size)
  rw [←Nat.sub_add_cancel (show 1 ≤ D.size by omega),pow_succ]
  omega

lemma modulus_bits (hx : Bounded D b x) (hy : Bounded D c y) :
    block D x y * 2^D.size ≤ b+c+5*D+13 := by
  have size : (D+1).size ≤ D+1 := Nat.size_le.mpr (Nat.lt_two_pow_self)
  rw [exponent]
  refine (Nat.div_mul_le_self _ _).trans ?_
  rw [needed,pow_succ]
  have := hx.bits_le
  have := hy.bits_le
  have := padding_size D
  omega

/-- One table of each length, shared between uses of the corresponding
butterfly outputs. A merge evaluates two entries per butterfly. -/
def butterflies : ℕ → ℕ
  | 0 => 0
  | k+1 => 2*butterflies k + 2^k

lemma butterfly_count (k : ℕ) : 2*butterflies k = k*2^k := by
  induction k with
  | zero => simp [butterflies]
  | succ k ih =>
    rw [butterflies,ih,pow_succ]
    ring

lemma transform_count (D : ℕ) :
    butterflies (D.size+1) ≤ 2*(D+1)*(D.size+1) := by
  have h := butterfly_count (D.size+1)
  rw [pow_succ] at h
  nlinarith [Nat.mul_le_mul_right (D.size+1) (padding_size D)]

end CertifiedRoots.AllRoots.IntegerProduct
