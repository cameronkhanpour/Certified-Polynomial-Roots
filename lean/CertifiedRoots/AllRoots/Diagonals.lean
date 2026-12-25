import CertifiedRoots.AllRoots.Triangular
import CertifiedRoots.CoefficientDensity

/-! Entries of the transposed multiplication operator. When column c is
below the cut l we shift the upper tail. Otherwise we subtract the shifted
lower tail. Each pair (l,j) uses one diagonal, with no collisions if
either index is held fixed. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Sparse
open Finset

def columns (n l j : ℕ) := if l < j then range l else Ico l n

def tile (n l j : ℕ) (z : ℂ) : Mat n := WithLp.toLp 2 fun p =>
  if p.1.val ∈ columns n l j ∧ p.2.val + l = p.1.val + j then
    (if l < j then z else -z)
  else 0

variable {n l j : ℕ}

private theorem spikeCount (hj : j ≤ n) :
    (∑ l ∈ range (n+1), (columns n l j).card)*2 ≤ n*(n+1) := by
  have lo : ∑ l ∈ range j, (columns n l j).card = ∑ l ∈ range j, l :=
    sum_congr rfl fun i hi => by simp [columns,mem_range.mp hi]
  have hi : ∑ l ∈ range (n-j+1), (columns n (j+l) j).card =
      ∑ l ∈ range (n-j+1), l := by
    rw [← sum_range_reflect (fun i => i) (n-j+1)]
    apply sum_congr rfl
    intro i _
    simp [columns,Nat.not_lt.mpr (Nat.le_add_right j i)]
    omega
  conv_lhs => arg 1; arg 1; rw [show n+1 = j+(n-j+1) by omega]
  rw [sum_range_add,lo,hi,add_mul,sum_range_id_mul_two,sum_range_id_mul_two,
    Nat.add_sub_cancel,mul_comm (n-j+1)]
  exact Bounds.CoefficientDensity.spike_count n j hj

private theorem rowCount (hl : l ≤ n) :
    2*(∑ j ∈ range (n+1), (columns n l j).card) ≤ n*(n+1) := by
  have lo : ∑ j ∈ range (l+1), (columns n l j).card = (l+1)*(n-l) := by
    calc
      _ = ∑ _ ∈ range (l+1), (n-l) :=
        sum_congr rfl fun i hi => by
          simp [columns,not_lt.mpr (Nat.le_of_lt_succ (mem_range.mp hi))]
      _ = _ := by simp
  have hi : ∑ j ∈ range (n-l), (columns n l (l+1+j)).card = (n-l)*l := by
    calc
      _ = ∑ _ ∈ range (n-l), l := sum_congr rfl fun i _ => by
        simp [columns, show l < l+1+i by omega]
      _ = _ := by simp
  conv_lhs => arg 2; arg 1; rw [show n+1 = l+1+(n-l) by omega]
  rw [sum_range_add,lo,hi,show 2*((l+1)*(n-l)+(n-l)*l) = 2*(2*l+1)*(n-l) by ring]
  exact Bounds.CoefficientDensity.test_count n l hl

theorem tile_row (_hl : l ≤ n) (hj : j ≤ n) (z : ℂ) (c : Fin n) (v : ℕ → ℂ) :
    ∑ t : Fin n, tile n l j z (c,t) * v t.val =
      if c.val ∈ columns n l j then (if l < j then z else -z) * v (c.val+j-l) else 0 := by
  by_cases h : c.val ∈ columns n l j
  · have h1 : l ≤ c.val+j ∧ c.val+j-l < n := by
      unfold columns at h
      split at h
      · have := mem_range.mp h; omega
      · have := mem_Ico.mp h; omega
    let t : Fin n := ⟨c.val+j-l,h1.2⟩
    rw [sum_eq_single t]
    · simp [tile,h,t,Nat.sub_add_cancel h1.1]
    · intro t' _ ne
      have ht : t'.val + l ≠ c.val + j := by
        intro eq
        apply ne
        apply Fin.ext
        dsimp [t]
        omega
      simp [tile,ht]
    · simp
  · simp [tile,h]

private theorem tile_mass (hl : l ≤ n) (hj : j ≤ n) (z : ℂ) :
    ‖tile n l j z‖^2 = (columns n l j).card * ‖z‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  have eq (c : Fin n) : ∑ t : Fin n, ‖tile n l j z (c,t)‖^2 =
      if c.val ∈ columns n l j then ‖z‖^2 else 0 := by
    by_cases h : c.val ∈ columns n l j
    · have h1 : l ≤ c.val+j ∧ c.val+j-l < n := by
        unfold columns at h
        split at h
        · have := mem_range.mp h; omega
        · have := mem_Ico.mp h; omega
      let t : Fin n := ⟨c.val+j-l,h1.2⟩
      rw [sum_eq_single t]
      · by_cases ht : l < j <;> simp [tile,h,t,ht,Nat.sub_add_cancel h1.1]
      · intro t' _ ne
        have ht : t'.val + l ≠ c.val + j := by
          intro e
          apply ne
          apply Fin.ext
          dsimp [t]
          omega
        simp [tile,ht]
      · simp
    · simp [tile,h]
  simp_rw [eq]
  rw [Fin.sum_univ_eq_sum_range (fun c => if c ∈ columns n l j then ‖z‖^2 else 0),
    ← sum_filter]
  have sub : columns n l j ⊆ range n := by
    unfold columns
    split
    · exact range_mono hl
    · exact fun _ h => mem_range.mpr (mem_Ico.mp h).2
  rw [filter_mem_eq_inter, inter_eq_right.mpr sub,sum_const,nsmul_eq_mul]

private theorem disjoint_sum (s : Finset ℕ) (f : ℕ → Mat n)
    (h : ∀ p i j, f i p ≠ 0 → f j p ≠ 0 → i = j) :
    ‖∑ i ∈ s, f i‖^2 = ∑ i ∈ s, ‖f i‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq,WithLp.ofLp_sum,Finset.sum_apply]
  rw [sum_comm (s:=s)]
  apply sum_congr rfl
  intro p _
  by_cases hn : ∃ i ∈ s, f i p ≠ 0
  · obtain ⟨i,hi,ne⟩ := hn
    have z (j) (_ : j ∈ s) (hj : j ≠ i) : f j p = 0 :=
      by_contra fun nz => hj (h p j i nz ne)
    rw [sum_eq_single_of_mem i hi z, sum_eq_single_of_mem i hi]
    intro j hj e
    simp [z _ hj e]
  · push Not at hn
    rw [sum_eq_zero hn, sum_eq_zero (fun i hi => by simp [hn i hi])]
    simp

private lemma on_diag {p : Fin n × Fin n} {z : ℂ}
    (h : tile n l j z p ≠ 0) : p.2.val+l = p.1.val+j := by
  by_contra ne
  simp [tile,ne] at h

def scale (n : ℕ) := Real.sqrt ((n:ℝ)*(n+1)/2)

lemma scale_sq (n : ℕ) : scale n ^ 2 = (n:ℝ)*(n+1)/2 := Real.sq_sqrt (by positivity)

theorem spike {s : Finset ℕ} (hs : s ⊆ range (n+1)) (hj : j ≤ n) (w : ℕ → ℂ)
    (hw : ∀ l, ‖w l‖ ≤ 1) (z : ℂ) :
    ‖∑ l ∈ s, tile n l j (w l * z)‖ ≤ scale n * ‖z‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [disjoint_sum _ _ (by
    intro p i k a b
    have := on_diag a
    have := on_diag b
    omega),mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ l ∈ s, ((columns n l j).card : ℝ)*‖z‖^2 := by
      refine sum_le_sum fun l hl => ?_
      rw [tile_mass (Nat.le_of_lt_succ (mem_range.mp (hs hl))) hj,norm_mul]
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg _) (hw _)
    _ ≤ _ := by
      rw [← sum_mul,← Nat.cast_sum]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
      exact_mod_cast (Nat.mul_le_mul_right 2 (sum_le_sum_of_subset hs)).trans (spikeCount hj)

theorem single_test (hl : l ≤ n) (w : ℂ) (hw : ‖w‖ ≤ 1) (a : ℕ → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (ha : ∀ j, ‖a j‖ ≤ B) :
    ‖∑ j ∈ range (n+1), tile n l j (w * a j)‖ ≤ scale n * B := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hB)
  rw [disjoint_sum _ _ (by
    intro p i k u v
    have := on_diag u
    have := on_diag v
    omega),mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ j ∈ range (n+1), ((columns n l j).card : ℝ)*B^2 := by
      refine sum_le_sum fun j hj => ?_
      rw [tile_mass hl (Nat.le_of_lt_succ (mem_range.mp hj)),norm_mul]
      gcongr
      exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans (ha _)
    _ ≤ _ := by
      rw [← sum_mul,← Nat.cast_sum]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm _ (2:ℝ)]
      exact_mod_cast rowCount hl

end CertifiedRoots.AllRoots.Sparse
