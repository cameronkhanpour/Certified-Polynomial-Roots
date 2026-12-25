import CertifiedRoots.DyadicRecovery.Words
import Mathlib.Data.ZMod.ValMinAbs

/-! Exact short integer convolution. A half turn suffices for
orthogonality over a commutative ring, even with zero divisors.
The inverse transform divides by a unit and takes centered residues. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Convolution
open Polynomial Finset

section Ring
variable {R : Type*} [CommRing R] {a i j : ℕ} {w : R}

lemma two_blocks (w : R) (n : ℕ) :
    ∑ k ∈ range (n*2), w^k = (1+w^n)*∑ k ∈ range n, w^k := by
  rw [mul_two,sum_range_add,add_mul,one_mul,mul_sum]
  simp only [pow_add]

lemma vanish (h : w^(2^a:ℕ) = -1) (hi : 0 < i) (hu : i < 2^(a+1)) :
    ∑ k ∈ range (2^(a+1)), (w^i)^k = 0 := by
  induction a generalizing w i with
  | zero =>
    norm_num at h hu
    have : i = 1 := by omega
    simp [this,h,sum_range_succ]
  | succ a ih =>
    rw [pow_succ,two_blocks]
    rcases Nat.even_or_odd i with ⟨j,rfl⟩|ho
    · have hh : (w^2)^(2^a:ℕ) = -1 := by rw [←pow_mul,←pow_succ',h]
      rw [pow_succ _ (a+1)] at hu
      rw [← two_mul j,pow_mul,ih hh (by omega) (by omega),mul_zero]
    · rw [← pow_mul,mul_comm i,pow_mul,h,ho.neg_one_pow,add_neg_cancel,zero_mul]

lemma full (h : w^(2^a:ℕ) = -1) : w^(2^(a+1):ℕ) = 1 := by
  rw [pow_succ,pow_mul,h]; norm_num

lemma orthogonal (h : w^(2^a:ℕ) = -1) (hi : i < 2^(a+1)) (hj : j < 2^(a+1)) :
    (∑ k ∈ range (2^(a+1)), (w^k)^i * (w^k)^(2^(a+1)-j:ℕ)) =
      if i = j then (↑(2^(a+1):ℕ):R) else 0 := by
  let M := 2^(a+1)
  have e (k : ℕ) : (w^k)^i * (w^k)^(M-j) = (w^(i+(M-j)))^k := by
    rw [←pow_add,←pow_mul,mul_comm,pow_mul]
  change (∑ k ∈ range M, (w^k)^i * (w^k)^(M-j)) = if i = j then (M:R) else 0
  simp_rw [e]
  by_cases eq : i = j
  · rw [ite_eq_left eq,eq,Nat.add_sub_of_le (show j ≤ M from hj.le),full h]
    simp
  rw [ite_eq_right eq]
  rcases lt_or_gt_of_ne eq with lt|gt
  · exact vanish h (by omega) (by unfold M; omega)
  · rw [show i+(M-j) = M+(i-j) by unfold M; omega,pow_add,full h,one_mul]
    exact vanish h (by omega) (by omega)

def inverseSum (M : ℕ) (w : R) (f : ℕ → R) (j : ℕ) :=
  ∑ k ∈ range M, f k * (w^k)^(M-j)

theorem invert (h : w^(2^a:ℕ) = -1) (p : R[X]) (hp : p.natDegree < 2^(a+1))
    (hj : j < 2^(a+1)) :
    inverseSum (2^(a+1)) w (fun k => p.eval (w^k)) j =
      p.coeff j * (↑(2^(a+1):ℕ):R) := by
  unfold inverseSum
  simp_rw [eval_eq_sum_range' hp,sum_mul,mul_assoc]
  rw [sum_comm,Finset.sum_eq_single_of_mem j (mem_range.mpr hj)]
  · rw [←mul_sum,orthogonal h hj hj,ite_eq_left rfl]
  · intro i hi neq
    rw [←mul_sum,orthogonal h (mem_range.mp hi) hj,ite_eq_right neq,mul_zero]

end Ring

def modulus (a k : ℕ) := 2^(k*2^a)+1

instance (a k : ℕ) : NeZero (modulus a k) := ⟨by unfold modulus; positivity⟩

def transform (a k : ℕ) (p : ℤ[X]) (i : ℕ) : ZMod (modulus a k) :=
  (p.map (Int.castRingHom _)).eval (((2:ZMod (modulus a k))^k)^i)

def recover (a k : ℕ) (f : ℕ → ZMod (modulus a k)) (j : ℕ) : ℤ :=
  (inverseSum (2^(a+1)) ((2:ZMod (modulus a k))^k) f j *
    (↑(2^(a+1):ℕ):ZMod (modulus a k))⁻¹).valMinAbs

theorem signed {a k j : ℕ} (hk : 0 < k) (p : ℤ[X])
    (hp : p.natDegree < 2^(a+1)) (hj : j < 2^(a+1))
    (small : |p.coeff j| * 2 < (modulus a k:ℤ)) :
    recover a k (transform a k p) j = p.coeff j := by
  have unit : IsUnit (↑(2^(a+1):ℕ):ZMod (modulus a k)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (Nat.Coprime.pow_left _
      (Nat.coprime_two_left.mpr ((show Even (2:ℕ) from ⟨1,rfl⟩).pow_of_ne_zero
        (show k*2^a ≠ 0 by positivity)).add_one))
  rw [recover,ZMod.valMinAbs_spec]
  constructor
  · let w : ZMod (modulus a k) := 2^k
    have half : w^(2^a:ℕ) = -1 := DyadicRecovery.fermat_half_turn k (2^a)
    have eq := invert half (p.map (Int.castRingHom _)) (natDegree_map_le.trans_lt hp) hj
    unfold transform
    rw [eq,mul_assoc,ZMod.mul_inv_of_unit _ unit,mul_one,coeff_map]
    rfl
  · exact ⟨by linarith [neg_le_abs (p.coeff j)], by linarith [le_abs_self (p.coeff j)]⟩

theorem product {a k j : ℕ} (hk : 0 < k) (p q : ℤ[X])
    (len : p.natDegree+q.natDegree < 2^(a+1)) (hj : j < 2^(a+1))
    (small : |(p*q).coeff j| * 2 < (modulus a k:ℤ)) :
    recover a k (fun i => transform a k p i * transform a k q i) j = (p*q).coeff j := by
  have eq : transform a k (p*q) = fun i => transform a k p i * transform a k q i := by
    funext i
    rw [transform,Polynomial.map_mul,eval_mul]
    rfl
  rw [←eq]
  exact signed hk _ (natDegree_mul_le.trans_lt len) hj small

end CertifiedRoots.AllRoots.Convolution
