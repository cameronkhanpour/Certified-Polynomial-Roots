import CertifiedRoots.DyadicRecovery.Fourier
import CertifiedRoots.AllRoots.Heights

/-! The complementary sign recursion and its discrete first moment.
The exact normalization below handles the one-term start as well. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Sharpness
open Finset Polynomial DyadicRecovery.Fourier
variable {m : ℕ} {A B : ℂ[X]} {ω : ℂ}

def Signs (m : ℕ) (p : ℂ[X]) := ∀ i, ‖p.coeff i‖ = if i < m then 1 else 0

lemma Signs.degree (h : Signs m A) (hm : 0 < m) : A.natDegree = m-1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [← norm_eq_zero,h j,ite_eq_right (by omega)]
  · rw [← norm_ne_zero_iff,h,ite_eq_left (by omega)]
    exact one_ne_zero

lemma join (ha : Signs m A) (hb : Signs m B) :
    Signs (m+m) (A + X^m*B) ∧ Signs (m+m) (A - X^m*B) := by
  have eq (i) : ‖(A+X^m*B).coeff i‖ = (if i < m+m then 1 else 0) ∧
      ‖(A-X^m*B).coeff i‖ = (if i < m+m then 1 else 0) := by
    rw [coeff_add,coeff_sub,coeff_X_pow_mul']
    by_cases h : m ≤ i
    · have hz : A.coeff i = 0 := norm_eq_zero.mp ((ha i).trans (ite_eq_right (by omega)))
      rw [hz,ite_eq_left h,zero_add,zero_sub,norm_neg,hb (i-m)]
      simp only [show i-m < m ↔ i < m+m by omega, and_self]
    · rw [ite_eq_right h,add_zero,sub_zero,ha i,ite_eq_left (show i < m by omega),
        ite_eq_left (show i < m+m by omega)]
      exact ⟨rfl,rfl⟩
  exact ⟨fun i => (eq i).1,fun i => (eq i).2⟩

theorem rudin (d : ℕ) : ∃ A B, Signs (2^d) A ∧ Signs (2^d) B ∧
    ∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖^2 + ‖B.eval z‖^2 = 2*((2^d:ℕ):ℝ) := by
  induction d with
  | zero =>
    have s : Signs (2^0) 1 := by intro i; rw [coeff_one]; cases i <;> simp
    exact ⟨1,1,s,s,fun z _ => by norm_num⟩
  | succ d ih =>
    obtain ⟨A,B,ha,hb,h⟩ := ih
    rw [pow_succ,mul_two]
    refine ⟨_,_,(join ha hb).1,(join ha hb).2,?_⟩
    intro z hz
    rw [eval_add,eval_sub,eval_mul,eval_pow,eval_X,parallelogram_law_with_norm ℂ,
      norm_mul,norm_pow,hz,one_pow,one_mul,h z hz,Nat.cast_add]
    ring

lemma input (ha : Signs m A) : Signs (2*m) ((X^m-1)*A) := by
  rw [two_mul,sub_mul,one_mul,←neg_sub]
  intro i
  rw [coeff_neg,norm_neg]
  exact (join ha ha).2 i

lemma peak (hm : 0 < m) (ha : Signs m A) : Tropical.peak (2*m-1) ((X^m-1)*A) 1 = 1 := by
  have h := input ha
  apply le_antisymm
  · apply Tropical.largest_le
    intro i hi
    simp [DyadicRecovery.Rows.wt,h i,show i < 2*m by omega]
  · have lo := Tropical.below (DyadicRecovery.Rows.wt 1 ((X^m-1)*A)) (Nat.zero_le (2*m-1))
    rw [DyadicRecovery.Rows.wt,h 0,ite_eq_left (by omega),one_pow,mul_one] at lo
    exact lo

lemma moment (hm : 0 < m) (ha : Signs m A) (hω : IsPrimitiveRoot ω m)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖^2 ≤ 2*m) :
    (m:ℝ)^2 / Real.sqrt (2*m) ≤ ∑ i ∈ range m, ‖A.eval (ω^i)‖ := by
  have hx (t : ℕ) : grid m ω A.coeff t = A.eval (ω^t) := by
    rw [eval_eq_sum_range' (show A.natDegree < m by rw [ha.degree hm]; omega),grid]
    exact sum_congr rfl fun i _ => by rw [←pow_mul,←pow_mul,mul_comm i t]
  have e := parseval hm hω A.coeff
  simp only [hx] at e
  rw [sum_congr rfl (show ∀ k ∈ range m, ‖A.coeff k‖^2 = 1 from
    fun k hk => by rw [ha,ite_eq_left (mem_range.mp hk),one_pow]),
    sum_const,card_range,nsmul_eq_mul,mul_one,←sq] at e
  rw [div_le_iff₀ (by positivity),←e,sum_mul]
  apply sum_le_sum
  intro i hi
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
    (h _ (by rw [norm_pow,hω.norm'_eq_one hm.ne',one_pow]))) (norm_nonneg _)

end CertifiedRoots.AllRoots.Sharpness
