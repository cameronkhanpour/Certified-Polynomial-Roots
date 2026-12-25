import CertifiedRoots.AllRoots.Estimates
import CertifiedRoots.CoefficientDensity

/-! Sufficient tests for the coefficient-based returns. Each proof
takes bounds on the reconstructed product, not a stability hypothesis. -/

noncomputable section
namespace CertifiedRoots.AllRoots

open Finset Polynomial DyadicRecovery.Rows
variable {n : ℕ} {p q : ℂ[X]} {ε δ : ℝ}

theorem Stable.relax (h : Stable n p q ε) (le : ε ≤ δ) : Stable n p q δ := by
  intro R hr t ht
  refine (h R hr t ht).trans (sum_le_sum ?_)
  intro i _
  exact max_le_max (sub_le_sub (mul_le_mul_of_nonneg_right le (pos hr p i)) le_rfl) le_rfl

/-- It suffices to find a paying input subset, which may depend on
the radius and on the output subset. No computable sort is required. -/
theorem of_subsets
    (h : ∀ R, 0 < R → ∀ s ⊆ range (n+1),
      ∃ a ⊆ range (n+1), a.card = s.card ∧
        ∑ i ∈ s, wt R (q-p) i ≤ ε * ∑ i ∈ a, wt R p i) : Stable n p q ε := by
  intro R hr t _
  apply enough
  intro s hs
  obtain ⟨a,ha,eq,le⟩ := h R hr s hs
  rw [← eq]
  rw [mul_sum] at le
  exact le.trans (pay ha _)

/-- Proposition 3.5. The test in equation (3.2) uses `ε` for the
preprint's `β`. The two endpoint cases supply the zero padding. -/
theorem adjacent {x b : ℕ → ℝ} (he : 0 ≤ ε)
    (hx : ∀ i ≤ n, 0 ≤ x i) (lo : ∀ i ≤ n, x i ≤ ‖p.coeff i‖)
    (hi : ∀ i ≤ n, ‖(q-p).coeff i‖ ≤ b i)
    (test : ∀ i ≤ n, 2*b i ≤ ε * (x i +
      min (if i = 0 then 0 else x (i-1)) (if i = n then 0 else x (i+1)))) :
    Stable n p q ε := by
  apply of_subsets
  intro R hr s hs
  obtain ⟨a,ha,eq,le⟩ := Bounds.Adjacent.all_scales hx he hr.le test s hs
  refine ⟨a,ha,eq,le_trans ?_ (le.trans (mul_le_mul_of_nonneg_left ?_ he))⟩
  · apply sum_le_sum
    intro i his
    rw [wt,mul_comm]
    exact mul_le_mul_of_nonneg_left (hi i (Nat.le_of_lt_succ (mem_range.mp (hs his)))) (by positivity)
  · apply sum_le_sum
    intro i hia
    rw [wt,mul_comm]
    exact mul_le_mul_of_nonneg_right (lo i (Nat.le_of_lt_succ (mem_range.mp (ha hia)))) (by positivity)

/-- Row and column budgets for any nonnegative transport matrix,
including the two-anchor interpolation test. -/
theorem transport (he : 0 < ε) (A : ℕ → ℕ → ℝ)
    (nn : ∀ i j, 0 ≤ A i j)
    (row : ∀ i ≤ n, ∑ j ∈ range (n+1), A i j ≤ ε)
    (col : ∀ j ≤ n, ∑ i ∈ range (n+1), A i j ≤ ε)
    (bound : ∀ R, 0 < R → ∀ i ≤ n, wt R (q-p) i ≤
      ∑ j ∈ range (n+1), A i j * wt R p j) : Stable n p q ε := by
  intro R hr t ht
  let v := fun j => max (ε * wt R p j - t) 0 / ε
  have hv (j) : 0 ≤ v j := div_nonneg (le_max_right _ _) he.le
  have unit (i) (hi : i ≤ n) : max (wt R (q-p) i - t) 0 ≤
      ∑ j ∈ range (n+1), A i j * v j := by
    refine max_le (sub_le_iff_le_add'.mpr ((bound R hr i hi).trans ?_))
      (sum_nonneg fun j _ => mul_nonneg (nn i j) (hv j))
    calc
      _ ≤ ∑ j ∈ range (n+1), A i j * (t / ε + v j) := by
        apply sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (nn i j)
        unfold v
        rw [← add_div,le_div_iff₀ he]
        linarith [le_max_left (ε * wt R p j - t) (0:ℝ)]
      _ ≤ _ := by
        simp only [mul_add,sum_add_distrib,← sum_mul]
        refine add_le_add ((mul_le_mul_of_nonneg_right (row i hi)
          (div_nonneg ht he.le)).trans ?_) le_rfl
        rw [mul_div_cancel₀ _ he.ne']
  refine (sum_le_sum (fun i hi => unit i (Nat.le_of_lt_succ (mem_range.mp hi)))).trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (col j (Nat.le_of_lt_succ (mem_range.mp hj))) (hv j)).trans ?_
  unfold v
  rw [mul_div_cancel₀ _ he.ne']

/-- Universal test with the exact leading coefficient omitted. -/
theorem universal (he : 0 ≤ ε) (lead : q.coeff n = p.coeff n)
    (bound : ∀ R, 0 < R → ∀ i < n, ∃ j ≤ n, wt R (q-p) i ≤ ε * wt R p j) :
    Stable n p q (n*ε) := by
  intro R hr t ht
  let f := fun i => wt R p i
  obtain ⟨j,hj,hmax⟩ := exists_max_image (range (n+1)) f
    ⟨0,mem_range.mpr (by omega)⟩
  have total : ∑ i ∈ range (n+1), wt R (q-p) i ≤ n * ε * wt R p j := by
    rw [sum_range_succ,show wt R (q-p) n = 0 by simp [wt,lead],add_zero,mul_assoc]
    refine (sum_le_card_nsmul _ _ (ε * wt R p j) (fun i hi => ?_)).trans ?_
    · obtain ⟨k,hk,hb⟩ := bound R hr i (mem_range.mp hi)
      exact hb.trans (mul_le_mul_of_nonneg_left (hmax k (mem_range.mpr (by omega))) he)
    · simp
  apply enough
  intro s hs
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simp only [sum_empty, card_empty, Nat.cast_zero,zero_mul,zero_add]
    exact sum_nonneg fun _ _ => le_max_right _ _
  have a := pay (n:=n) (s:={j}) (x:=fun i => n * ε * wt R p i)
    (singleton_subset_iff.mpr hj) t
  rw [sum_singleton,card_singleton,Nat.cast_one,one_mul] at a
  refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => pos hr (q-p) i)).trans
    (total.trans (a.trans (add_le_add ?_ le_rfl)))
  exact le_mul_of_one_le_left ht (by exact_mod_cast card_pos.mpr hn)

end CertifiedRoots.AllRoots
