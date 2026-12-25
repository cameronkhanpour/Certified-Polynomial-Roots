import CertifiedRoots.AllRoots.IntegerGraeffe
import CertifiedRoots.AllRoots.Widths
import CertifiedRoots.AllRoots.GridExclusion

/-! A squaring is performed only after checking the guard on the
input mass. The bound is independent of root separation. -/
noncomputable section
namespace CertifiedRoots.AllRoots.IntegerProduct
open Polynomial Finset DyadicRecovery DyadicRecovery.Plan DyadicRecovery.Graeffe Grid Traversal
variable {a : Input} {g m i j : ℕ} {x : ℕ → ℂ} {e : ℝ}

lemma sign_norm (i : ℕ) (z : ℂ) : components ((-1:ℂ)^i*z) = components z := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',mul_assoc,neg_one_mul]
    simpa only [components,Complex.neg_re,Complex.neg_im,abs_neg] using ih

def can_square (m : ℕ) (x : ℕ → ℂ) (e : ℝ) (i : ℕ) :=
  Screening.safe m x e i ∧ DyadicRecovery.weight (Rounds.rows m x i) m < 2^(m+4*(m.size+6)+8)

lemma before_pass (safe : Screening.safe m x e j) (hi : i < j) : can_square m x e i :=
  ⟨⟨fun _ h => safe.1 _ (h.trans hi.le),fun _ h => safe.2 _ (h.trans hi)⟩,safe.2 i hi⟩

lemma square_bits (hv : a.Valid g) (hd : m ≤ a.degree g) (h : can_square m x e i) :
    Bounded m (650*a.L) (rows m x i) := by
  intro k hk
  have low : components (Rounds.rows m x i k) ≤ DyadicRecovery.weight (Rounds.rows m x i) m :=
    single_le_sum (f:=fun j => components (Rounds.rows m x i j))
      (fun _ _ => components_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hk))
  rw [rows_eq _ _ _ _ hk,liftRow,←Complex.ofReal_natCast,Shift.positive_scale (by positivity),
    units,Nat.cast_pow,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left (low.trans h.2.le) (by positivity)).trans ?_
  rw [←pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  unfold rowBits
  have : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  have := a.length_bound
  have := hv.short
  omega

theorem square_modulus (hv : a.Valid g) (hd : m ≤ a.degree g) (h : can_square m x e i) :
    block m (rows m x i) (opposite (rows m x i))*2^m.size ≤ 1500*a.L := by
  have v := square_bits hv hd h
  have w : Bounded m (650*a.L) (opposite (rows m x i)) := by
    intro k hk
    rw [opposite,sign_norm]
    exact v k hk
  exact (modulus_bits v w).trans (by have := hv.short; have := a.length_bound; omega)

end CertifiedRoots.AllRoots.IntegerProduct
