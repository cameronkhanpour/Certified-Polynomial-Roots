import CertifiedRoots.AllRoots.Chirps

/-! One polynomial product for each fixed low-frequency residue.
All high indices are output coefficients of that same product. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Chirp
open Finset Polynomial DyadicRecovery
open scoped ComplexConjugate

def convolve (v : ℝ) (f : ℕ) (x : ℕ → ℂ) : ℂ[X] :=
  let n := 2^f-1
  model x n *
    model (fun t => conj (table v f (gap t n))) (n+n)

def product (v : ℝ) (f a l : ℕ) (x : ℕ → ℂ) :=
  convolve v f (fun j => x j * first v f a l j)

def group (v : ℝ) (f a : ℕ) (x : ℕ → ℂ) (ω : ℂ) :=
  let k := index (f+a) ω
  let i := k/2^a
  (product v f a (k%2^a) x).coeff (2^f-1+i) * table v f i

lemma read (v : ℝ) (f i : ℕ) (x : ℕ → ℂ) (hi : i < 2^f) :
    (convolve v f x).coeff (2^f-1+i) =
      ∑ j ∈ range (2^f), x j * conj (table v f (gap i j)) := by
  let n := 2^f-1
  let p := model x n
  let q := model (fun t => conj (table v f (gap t n))) (n+n)
  change (p*q).coeff (n+i) = _
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ (fun r s => p.coeff r * q.coeff s)]
  have he : n+1 = 2^f := by unfold n; omega
  rw [←sum_subset (range_mono (show 2^f ≤ n+i+1 by omega)) (by
    intro j _ out
    rw [mem_range] at out
    rw [coeff_eq_zero_of_natDegree_lt
      ((show p.natDegree ≤ n from Graeffe.model_degree ..).trans_lt (by omega)),zero_mul])]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  unfold p q
  rw [Graeffe.model_coeff _ (mem_range.mpr (by omega)),
    Graeffe.model_coeff _ (mem_range.mpr (by omega)),
    show gap (n+i-j) n = gap i j by unfold gap; omega]

lemma component (v : ℝ) (f a l i : ℕ) (x : ℕ → ℂ) (hi : i < 2^f) :
    (product v f a l x).coeff (2^f-1+i) * table v f i =
      ∑ j ∈ range (2^f), x j * factor v f a l i j := by
  rw [product,read _ _ _ _ hi,sum_mul]
  exact sum_congr rfl fun _ _ => by simp only [factor,mul_assoc]

lemma group_eq (v : ℝ) (f a : ℕ) (x : ℕ → ℂ) {ω : ℂ}
    (hr : ω^(2^(f+a):ℕ) = 1) :
    group v f a x ω = ∑ j ∈ range (2^f), x j * entry v f a ω j := by
  have hi := (index_spec hr).1
  rw [pow_add] at hi
  exact component v f a _ _ _ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hi)

end CertifiedRoots.AllRoots.Chirp
