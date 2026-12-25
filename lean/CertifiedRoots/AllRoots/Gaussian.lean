import CertifiedRoots.AllRoots.Convolution

/-! Exact signed Gaussian-integer convolution with the bit padding
from the short-transform construction. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Convolution
open Polynomial Finset
variable {a k L b c j : ℕ} {p q : ℤ[X]}

structure Sized (L b : ℕ) (x : ℤ[X]) : Prop where
  len : x.natDegree < L
  bound : ∀ i, |x.coeff i| ≤ 2^b

lemma product_bound (hp : Sized L b p) (hq : Sized L c q) (j : ℕ) :
    |(p*q).coeff j| ≤ 2*(L:ℤ)*(2^b*2^c) := by
  by_cases hj : j < 2*L
  · rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ (fun i t => p.coeff i*q.coeff t)]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _ ∈ range (j+1), (2:ℤ)^b*2^c := sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (hp.bound _) (hq.bound _) (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [sum_const,card_range,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show j+1 ≤ 2*L by omega))
          (by positivity)
  · have h := natDegree_mul_le (p:=p) (q:=q)
    rw [coeff_eq_zero_of_natDegree_lt (by have := hp.len; have := hq.len; omega),abs_zero]
    positivity

lemma padding (width : b+c+L.size+3 ≤ k*2^a) :
    (2*(L:ℤ)*(2^b*2^c) + 2*L*(2^b*2^c))*2 < (modulus a k:ℤ) := by
  have lo : (L:ℤ) ≤ 2^L.size := by exact_mod_cast (Nat.lt_size_self L).le
  have h : (2:ℤ)^(b+c+L.size+3) ≤ 2^(k*2^a) := pow_le_pow_right₀ (by norm_num) width
  rw [pow_add,pow_add,pow_add] at h
  unfold modulus
  push_cast
  linarith [mul_le_mul_of_nonneg_right lo (show 0 ≤ (2:ℤ)^b*2^c by positivity)]

/-- Real and imaginary output by two inverse transforms. The input
polynomials are the respective real and imaginary coefficient arrays. -/
theorem gaussian {p' q' : ℤ[X]} {l m : ℕ}
    (hp : Sized l b p) (hp' : Sized l b p') (hq : Sized m c q) (hq' : Sized m c q')
    (hl : l ≤ L) (hm : m ≤ L) (len : l+m ≤ 2^(a+1)+1)
    (width : b+c+L.size+3 ≤ k*2^a) (hj : j < 2^(a+1)) :
    recover a k (fun i => transform a k p i * transform a k q i -
      transform a k p' i * transform a k q' i) j = (p*q-p'*q').coeff j ∧
    recover a k (fun i => transform a k p i * transform a k q' i +
      transform a k p' i * transform a k q i) j = (p*q'+p'*q).coeff j := by
  have hk : 0 < k := by by_contra! h; rw [show k = 0 by omega,zero_mul] at width; omega
  have deg {x y : ℤ[X]} (hx : Sized l b x) (hy : Sized m c y) :
      (x*y).natDegree < 2^(a+1) :=
    natDegree_mul_le.trans_lt (by have := hx.len; have := hy.len; omega)
  have bound {x y : ℤ[X]} (hx : Sized l b x) (hy : Sized m c y) :
      |(x*y).coeff j| ≤ 2*(L:ℤ)*(2^b*2^c) :=
    product_bound ⟨hx.len.trans_le hl,hx.bound⟩ ⟨hy.len.trans_le hm,hy.bound⟩ _
  have sub : transform a k (p*q-p'*q') = fun i =>
      transform a k p i * transform a k q i - transform a k p' i * transform a k q' i := by
    funext i
    rw [transform,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,eval_sub,eval_mul,eval_mul]
    rfl
  have add : transform a k (p*q'+p'*q) = fun i =>
      transform a k p i * transform a k q' i + transform a k p' i * transform a k q i := by
    funext i
    rw [transform,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,eval_add,eval_mul,eval_mul]
    rfl
  rw [←sub,←add]
  constructor
  · apply signed hk _ (natDegree_sub_le .. |>.trans_lt
      (max_lt (deg hp hq) (deg hp' hq'))) hj
    rw [coeff_sub]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((abs_sub ..).trans (add_le_add (bound hp hq) (bound hp' hq'))) (by decide)) (padding width)
  · apply signed hk _ (natDegree_add_le .. |>.trans_lt
      (max_lt (deg hp hq') (deg hp' hq))) hj
    rw [coeff_add]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((abs_add_le ..).trans (add_le_add (bound hp hq') (bound hp' hq))) (by decide)) (padding width)

end CertifiedRoots.AllRoots.Convolution
