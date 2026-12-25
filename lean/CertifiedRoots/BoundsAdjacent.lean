module
public import Mathlib.Tactic

/-!
# A two-coefficient all-scale certificate

The packed checker bounds the coefficient errors before reducing them
to a single norm. The hypotheses below concern those real bounds, not
the implementation of the product. Zero padding is sufficient at the
ends because the cyclic wrap contributes nonnegative mass.
-/

public section
noncomputable section
namespace CertifiedRoots.Bounds.Adjacent
open Finset

/-- A pointwise bound by the mean of two permutations suffices. For a
given selection either that selection or its image pays for it. -/
theorem transfer {n : ℕ} {x e : ℕ → ℝ} {β : ℝ} (f : ℕ → ℕ)
    (hf : ∀ i ≤ n, f i ≤ n) (hi : Set.InjOn f (↑(range (n+1))))
    (h : ∀ i ≤ n, 2 * e i ≤ β * (x i + x (f i)))
    (s : Finset ℕ) (hs : s ⊆ range (n+1)) :
    ∃ t ⊆ range (n+1), t.card = s.card ∧ (∑ i ∈ s, e i) ≤ β * ∑ i ∈ t, x i := by
  have le : ∀ i ∈ s, i ≤ n := fun i h' => Nat.le_of_lt_succ (mem_range.mp (hs h'))
  have inj : Set.InjOn f (↑s) := hi.mono (show (↑s : Set ℕ) ⊆ ↑(range (n+1)) from hs)
  have bound := sum_le_sum (s := s) (fun i hi => h i (le i hi))
  rw [← mul_sum, ← mul_sum, sum_add_distrib, ← sum_image inj, mul_add] at bound
  by_cases ok : (∑ i ∈ s, e i) ≤ β * ∑ i ∈ s, x i
  · exact ⟨s, hs, rfl, ok⟩
  refine ⟨s.image f, ?_, card_image_of_injOn inj, by linarith⟩
  intro j hj
  obtain ⟨i, hi', rfl⟩ := mem_image.mp hj
  exact mem_range.mpr (Nat.lt_succ_of_le (hf i (le i hi')))

/-- With zero padding on both sides, one minimum suffices for every
positive radius and every number of selected terms. -/
theorem all_scales {n : ℕ} {x e : ℕ → ℝ} {β r : ℝ}
    (hx : ∀ i ≤ n, 0 ≤ x i) (hb : 0 ≤ β) (hr : 0 ≤ r)
    (h : ∀ i ≤ n, 2 * e i ≤ β * (x i +
      min (if i = 0 then 0 else x (i-1)) (if i = n then 0 else x (i+1))))
    (s : Finset ℕ) (hs : s ⊆ range (n+1)) :
    ∃ t ⊆ range (n+1), t.card = s.card ∧
      (∑ i ∈ s, r^i * e i) ≤ β * ∑ i ∈ t, r^i * x i := by
  have step (i : ℕ) (hi : i ≤ n) :
      2 * (r^i * e i) ≤ β * (r^i * x i + r^i *
        min (if i = 0 then 0 else x (i-1)) (if i = n then 0 else x (i+1))) := by
    rw [← mul_add, mul_left_comm β, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h i hi) (pow_nonneg hr i)
  rcases le_total r 1 with small | large
  · refine transfer (fun i => if i = 0 then n else i-1) ?_ ?_ ?_ s hs
    · intro i hi
      split <;> omega
    · intro i hi j hj
      simp only [mem_coe, mem_range] at hi hj
      dsimp only
      split_ifs <;> omega
    · intro i hi
      refine (step i hi).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hb)
      apply (mul_le_mul_of_nonneg_left (min_le_left _ _) (pow_nonneg hr i)).trans
      split
      · simp only [mul_zero]
        exact mul_nonneg (pow_nonneg hr _) (hx n le_rfl)
      · exact mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hr small (by omega)) (hx _ (by omega))
  · refine transfer (fun i => if i = n then 0 else i+1) ?_ ?_ ?_ s hs
    · intro i hi
      split <;> omega
    · intro i _ j _ hij
      by_cases hi : i = n
      · by_cases hj : j = n
        · exact hi.trans hj.symm
        · simp [hi, hj] at hij
      · by_cases hj : j = n
        · simp [hi, hj] at hij
        · simpa [hi, hj] using hij
    · intro i hi
      refine (step i hi).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hb)
      apply (mul_le_mul_of_nonneg_left (min_le_right _ _) (pow_nonneg hr i)).trans
      split
      · simp only [mul_zero]
        exact mul_nonneg (pow_nonneg hr _) (hx 0 (Nat.zero_le _))
      · exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ large (by omega)) (hx _ (by omega))

end CertifiedRoots.Bounds.Adjacent
