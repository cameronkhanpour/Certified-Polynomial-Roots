import CertifiedRoots.AllRoots.Balanced

/-! Single-step translation by the balanced tree, clearing one
common denominator before convolution and flooring only at the end. -/
noncomputable section
namespace CertifiedRoots.AllRoots.IntegerProduct
open Polynomial Finset DyadicRecovery DyadicRecovery.Screen Grid Traversal
variable {D : ℕ} {p : ℂ[X]} {x : ℂ}

def line (x : ℂ) := C (numerator x 1)+ C (128:ℂ)*X
def lifted (D : ℕ) (p : ℂ[X]) (i : ℕ) := (256:ℂ)^(D-i)*p.coeff i
def numeratorRow (D : ℕ) (p : ℂ[X]) (x : ℂ) := (tree (line x) (lifted D p) D.size).2 0

lemma line_whole (hx : Exact (numerator x 1)) : Whole (line x) := by
  refine (whole_C hx).add ?_
  intro i
  rw [coeff_C_mul,coeff_X]
  split
  · rw [mul_one]; simpa using Exact.nat 128
  · rw [mul_zero]; exact Exact.zero

lemma line_cap (x : ℂ) : (line x).natDegree ≤ 1 :=
  (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_C_mul_le ..).trans (by simp)))

lemma lift_whole (hp : Whole p) (D i : ℕ) : Exact (lifted D p i) := by
  have h : Exact (256:ℂ) := by simpa using Exact.nat 256
  exact (h.pow _).mul (hp i)

lemma numerator_eq (hp : Whole p) (hd : p.natDegree ≤ D) (hx : Exact (numerator x 1)) :
    numeratorRow D p x = C ((256:ℂ)^D)*shifted p x (side 1) := by
  have b := balanced (line_whole hx) (line_cap x) (lift_whole hp D) D.size
  rw [numeratorRow,b.formula]
  apply Polynomial.funext
  intro z
  rw [eval_finsetSum,eval_mul,eval_C,shifted,eval_comp,eval_add,eval_C,eval_mul,eval_C,eval_X,
    eval_eq_sum_range' (Nat.lt_succ_of_le hd),mul_sum]
  have sub : range (D+1) ⊆ range (2^D.size) := range_mono (Nat.lt_size_self D)
  rw [←sum_subset sub (by
    intro i _ hi
    simp only [mem_range] at hi
    simp [lifted,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (show D < i by omega))])]
  refine sum_congr rfl fun i hi => ?_
  rw [eval_mul,eval_C,eval_pow,Nat.zero_add,lifted]
  have fac : (line x).eval z = 256*(x+(side 1:ℂ)*z) := by
    simp only [line,eval_add,eval_C,eval_mul,eval_X,numerator,side]
    push_cast
    ring
  rw [fac,mul_pow]
  have scale : (256:ℂ)^(D-i)*256^i = 256^D := by
    rw [←pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hi))]
  linear_combination p.coeff i*(x+(side 1:ℂ)*z)^i * scale

def digits (z : ℂ) : ℤ × ℤ := (⌊z.re⌋,⌊z.im⌋)

lemma Exact.embed_digits {z : ℂ} (h : Exact z) : embed (digits z) = z := by
  obtain ⟨⟨a,b⟩,rfl⟩ := h
  simp [digits,embed]

def single (p : ℂ[X]) (D : ℕ) (x : ℂ) (m : ℕ) :=
  model (fun i => divide (digits ((numeratorRow D p x).coeff i)) (256^D)) m

theorem single_eq (hp : Whole p) (hd : p.natDegree ≤ D)
    (hx : Exact (numerator x 1)) (m : ℕ) :
    single p D x m = floorRow (shifted p x (side 1)) m := by
  have h : Whole (numeratorRow D p x) :=
    (balanced (line_whole hx) (line_cap x) (lift_whole hp D) D.size).grid 0
  unfold single floorRow
  congr 1
  funext i
  rw [divide_floor,(h i).embed_digits,numerator_eq hp hd hx,coeff_C_mul,
    Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))]

end CertifiedRoots.AllRoots.IntegerProduct
