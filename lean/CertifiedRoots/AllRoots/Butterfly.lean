import CertifiedRoots.AllRoots.Gaussian
import CertifiedRoots.AllRoots.Transform

/-! Radix-two realization of the short transform. A node uses the
two half-size result tables at the same low index, multiplied by the
signed power of the generator for its full index. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Convolution
open Finset Polynomial

def fft {R : Type*} [CommRing R] : ℕ → R → (ℕ → R) → ℕ → R
  | 0, _, x => fun _ => x 0
  | a+1, w, x =>
    let even := fft a (w^2) (fun i => x (2*i))
    let odd := fft a (w^2) (fun i => x (2*i+1))
    fun j => even (j%2^a) + odd (j%2^a) * w^j

theorem fft_sum {R : Type*} [CommRing R] (a : ℕ) (w : R) (x : ℕ → R)
    (h : w^(2^a:ℕ) = 1) (j : ℕ) :
    fft a w x j = ∑ i ∈ range (2^a), x i * (w^j)^i := by
  induction a generalizing w x j with
  | zero => simp [fft]
  | succ a ih =>
    have unit : (w^2)^(2^a:ℕ) = 1 := by rw [←pow_mul,←pow_succ',h]
    have mod : (w^2)^(j%2^a) = (w^j)^2 := by
      conv => rhs; rw [←pow_mul,mul_comm j,pow_mul]
      conv => rhs; rw [←Nat.mod_add_div j (2^a),pow_add,pow_mul,unit,one_pow,mul_one]
    simp only [fft]
    rw [ih _ _ unit,ih _ _ unit,mod,pow_succ' (2:ℕ) a,Transform.block]
    rw [sum_range_succ _ 1, sum_range_one]
    simp only [Nat.add_zero,sum_mul,pow_succ,pow_mul,mul_assoc]

variable {a k j : ℕ} {p q : ℤ[X]}

def forward (a k : ℕ) (p : ℤ[X]) : ℕ → ZMod (modulus a k) :=
  fft (a+1) (2^k) (fun i => p.coeff i)

def back (a k : ℕ) (y : ℕ → ZMod (modulus a k)) (j : ℕ) : ℤ :=
  (fft (a+1) (2^k) y (2^(a+1)-j) * (↑(2^(a+1):ℕ):ZMod (modulus a k))⁻¹).valMinAbs

lemma forward_eq (hp : p.natDegree < 2^(a+1)) : forward a k p = transform a k p := by
  funext j
  have h : (p.map (Int.castRingHom (ZMod (modulus a k)))).natDegree < 2^(a+1) :=
    natDegree_map_le.trans_lt hp
  rw [forward,fft_sum _ _ _ (full (a:=a) (w:=(2:ZMod (modulus a k))^k) (DyadicRecovery.fermat_half_turn k (2^a))),transform,eval_eq_sum_range' h]
  simp only [coeff_map,Int.coe_castRingHom]

lemma back_eq (a k : ℕ) (y : ℕ → ZMod (modulus a k)) (j : ℕ) :
    back a k y j = recover a k y j := by
  rw [back,fft_sum _ _ _ (full (a:=a) (w:=(2:ZMod (modulus a k))^k) (DyadicRecovery.fermat_half_turn k (2^a))),recover,inverseSum]
  congr 3
  funext i
  simp only [←pow_mul,mul_right_comm k (2^(a+1)-j) i]

theorem butterflies {p' q' : ℤ[X]} {l m L b c : ℕ}
    (hp : Sized l b p) (hp' : Sized l b p') (hq : Sized m c q) (hq' : Sized m c q')
    (hl : l ≤ L) (hm : m ≤ L) (len : l+m ≤ 2^(a+1)+1)
    (width : b+c+L.size+3 ≤ k*2^a) (hj : j < 2^(a+1)) :
    back a k (fun i => forward a k p i * forward a k q i -
      forward a k p' i * forward a k q' i) j = (p*q-p'*q').coeff j ∧
    back a k (fun i => forward a k p i * forward a k q' i +
      forward a k p' i * forward a k q i) j = (p*q'+p'*q).coeff j := by
  have l1 := hp.len
  have l2 := hp'.len
  have m1 := hq.len
  have m2 := hq'.len
  simp only [back_eq,forward_eq (show p.natDegree < 2^(a+1) by omega),
    forward_eq (show p'.natDegree < 2^(a+1) by omega),
    forward_eq (show q.natDegree < 2^(a+1) by omega),
    forward_eq (show q'.natDegree < 2^(a+1) by omega)]
  exact gaussian hp hp' hq hq' hl hm len width hj

end CertifiedRoots.AllRoots.Convolution
