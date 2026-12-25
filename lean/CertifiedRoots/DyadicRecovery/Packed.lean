import CertifiedRoots.DyadicRecovery.Convolution
import CertifiedRoots.DyadicRecovery.Transfer

/-!
# A coefficient of a product of two uncertain factor rows

The errors here are absolute component sums per coefficient, after
converting the integer records back to their mathematical scales.
The number of times two uncertainties can interact is at most one
plus the smaller degree, including a possible central coefficient.
-/

namespace CertifiedRoots.DyadicRecovery.Packed

open Polynomial Finset

noncomputable section

def conv (a b : ℕ → ℂ) (n m k : ℕ) : ℂ :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (m+1), if i+j=k then a i*b j else 0

def mass (a : ℕ → ℂ) (n : ℕ) := ∑ i ∈ range (n+1), components (a i)

def total (n m k : ℕ) (v : ℕ → ℕ → ℝ) :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (m+1), if i+j=k then v i j else 0

lemma coefficient (a b : ℕ → ℂ) (n m k : ℕ) :
    ((model a n)*(model b m)).coeff k = conv a b n m k := by
  rw [model,model,Finset.sum_mul,finsetSum_coeff,conv]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm,← map_mul,← pow_add,coeff_C_mul_X_pow]
  simp [eq_comm]

lemma rebuild (p : ℂ[X]) (n : ℕ) (hp : p.natDegree ≤ n) :
    model p.coeff n = p := by
  apply Polynomial.funext
  intro z
  rw [eval_model,eval_eq_sum_range' (Nat.lt_succ_of_le hp)]

lemma fixed (i m k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ j ∈ range (m+1), if i+j=k then x else 0) ≤ x := by
  by_cases h : ∃ j ∈ range (m+1), i+j=k
  · obtain ⟨j,hj,hk⟩ := h
    rw [Finset.sum_eq_single_of_mem j hj,ite_eq_left hk]
    intro l _ hl
    rw [ite_eq_right (by omega : ¬i+l=k)]
  · push Not at h
    rw [Finset.sum_eq_zero (fun j hj => ite_eq_right (h j hj))]
    exact hx

lemma transpose (n m k : ℕ) (v : ℕ → ℕ → ℝ) :
    total n m k v = total m n k (fun j i => v i j) := by
  unfold total
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    rw [Nat.add_comm i j]

lemma first (n m k : ℕ) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) :
    total n m k (fun i _ => u i) ≤ ∑ i ∈ range (n+1), u i :=
  sum_le_sum fun i _ => fixed i m k (hu i)

lemma second (n m k : ℕ) (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i) :
    total n m k (fun _ j => v j) ≤ ∑ j ∈ range (m+1), v j := by
  rw [transpose]
  exact first m n k v hv

lemma pairs (n m k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    total n m k (fun _ _ => x) ≤ (((n+m)/2:ℕ)+1:ℝ)*x := by
  have bound (d : ℕ) (hd : d ≤ (n+m)/2) :
      (∑ _i ∈ range (d+1), x) ≤ (((n+m)/2:ℕ)+1:ℝ)*x := by
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hd) hx
  by_cases h : n ≤ m
  · exact (first n m k (fun _ => x) (fun _ => hx)).trans (bound n (by omega))
  · exact (second n m k (fun _ => x) (fun _ => hx)).trans (bound m (by omega))

lemma distributive (n m k : ℕ) (a b : ℕ → ℕ → ℝ) :
    total n m k (fun i j => a i j + b i j) = total n m k a + total n m k b := by
  unfold total
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split <;> simp

variable {A B a b : ℕ → ℂ} {α β : ℝ} {n m : ℕ}

lemma cross {A B a b : ℂ} (hα : 0 ≤ α)
    (ha : components (A-a) ≤ α) (hb : components (B-b) ≤ β) :
    components (A*B - a*b) ≤ components a*β + components b*α + α*β := by
  rw [show A*B-a*b = a*(B-b)+b*(A-a)+(A-a)*(B-b) by ring]
  refine (components_add ..).trans (add_le_add ((components_add ..).trans
    (add_le_add ?_ ?_)) ?_)
  · exact (components_mul ..).trans (mul_le_mul_of_nonneg_left hb (components_nonneg _))
  · exact (components_mul ..).trans (mul_le_mul_of_nonneg_left ha (components_nonneg _))
  · exact (components_mul ..).trans (mul_le_mul ha hb (components_nonneg _) hα)

theorem propagated (k : ℕ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ha : ∀ i ≤ n, components (A i-a i) ≤ α)
    (hb : ∀ j ≤ m, components (B j-b j) ≤ β) :
    components (conv A B n m k - conv a b n m k) ≤
      mass a n*β + mass b m*α + (((n+m)/2:ℕ)+1:ℝ)*(α*β) := by
  let f (i _j : ℕ) := components (a i)*β
  let g (_i j : ℕ) := components (b j)*α
  have h₁ : total n m k f ≤ mass a n*β := by
    rw [mass,Finset.sum_mul]
    exact first n m k _ (fun _ => mul_nonneg (components_nonneg _) hβ)
  have h₂ : total n m k g ≤ mass b m*α := by
    rw [mass,Finset.sum_mul]
    exact second n m k _ (fun _ => mul_nonneg (components_nonneg _) hα)
  refine le_trans ?_ (add_le_add (add_le_add h₁ h₂) (pairs n m k (mul_nonneg hα hβ)))
  rw [← distributive,← distributive,conv,conv,← Finset.sum_sub_distrib]
  refine (components_sum _).trans (sum_le_sum fun i hi => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (components_sum _).trans (sum_le_sum fun j hj => ?_)
  by_cases e : i+j=k
  · simp only [ite_eq_left e]
    exact cross hα (ha i (Nat.le_of_lt_succ (mem_range.mp hi)))
      (hb j (Nat.le_of_lt_succ (mem_range.mp hj)))
  · simp [e,components]

end
end CertifiedRoots.DyadicRecovery.Packed
