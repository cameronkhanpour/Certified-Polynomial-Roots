import CertifiedRoots.DyadicRecovery.Cell
import Mathlib.Algebra.Polynomial.Expand

/-!
# Compressed lifts

For each variable scale, the first discrepancy fits between successive
nonzero slots of the compressed cofactor. These identities and the
one-factor division bound avoid a loss of √m at first order.
-/

namespace CertifiedRoots.DyadicRecovery.LiftBlocks

noncomputable section
open Finset Polynomial

variable {m d : ℕ} {D G : ℂ[X]}

/-- The `j`-th coefficient of a block only sees that position of D. -/
theorem one_slot (hm : 0 < m) (hD : D.natDegree < m) (G : ℂ[X]) (i j : ℕ) (hj : j < m) :
    ((expand ℂ m G)*D).coeff (m*i+j) = G.coeff i * D.coeff j := by
  rw [coeff_mul, sum_eq_single (m*i,j)]
  · exact congrArg (fun x => x*D.coeff j) (coeff_expand_mul' hm G i)
  · rintro ⟨a,b⟩ h ne
    change (expand ℂ m G).coeff a * D.coeff b = 0
    by_cases hb : b < m
    · rw [coeff_expand hm]
      split
      · rename_i hdiv
        obtain ⟨k,rfl⟩ := hdiv
        have eq : m*k+b = m*i+j := mem_antidiagonal.mp h
        have mod := congrArg (fun t => t % m) eq
        simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hj] at mod
        exact (ne (Prod.ext (by dsimp; omega) mod)).elim
      · exact zero_mul _
    · rw [coeff_eq_zero_of_natDegree_lt (show D.natDegree < b by omega), mul_zero]
  · intro h
    exact (h (mem_antidiagonal.mpr rfl)).elim

theorem blocks (hm : 0 < m) (hD : D.natDegree < m) (G : ℂ[X]) (d : ℕ) :
    ∑ k ∈ range (m*d), ‖(expand ℂ m G*D).coeff k‖^2 =
    (∑ i ∈ range d, ‖G.coeff i‖^2) * ∑ j ∈ range m, ‖D.coeff j‖^2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, add_mul]
    rw [add_right_inj]
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [one_slot hm hD G d j (mem_range.mp hj), norm_mul, mul_pow]

theorem max_slot (hm : 0 < m) (hD : D.natDegree < m) {u v : ℝ}
    (hu : 0 ≤ u) (hg : ∀ i < d, ‖G.coeff i‖ ≤ u) (hd : ∀ j < m, ‖D.coeff j‖ ≤ v)
    (k : ℕ) (hk : k < m*d) : ‖(expand ℂ m G*D).coeff k‖ ≤ u*v := by
  have h := (Nat.div_lt_iff_lt_mul hm).mpr (show k < d*m by rwa [mul_comm])
  have hr := Nat.mod_lt k hm
  conv_lhs => arg 1; arg 2; rw [← Nat.div_add_mod k m]
  rw [one_slot hm hD, norm_mul]
  · exact mul_le_mul (hg _ h) (hd _ hr) (norm_nonneg _) hu
  · exact hr

/-- Write F in compressed coordinates, with a scaled binomial. -/
def mulLinear (G : ℂ[X]) (a b : ℂ) : ℂ[X] := C a * (G*X) - C b * G

variable {a b : ℂ}

lemma next (G : ℂ[X]) (a b : ℂ) (i : ℕ) :
    (mulLinear G a b).coeff (i+1) = a*G.coeff i - b*G.coeff (i+1) := by
  rw [mulLinear,coeff_sub,coeff_C_mul,coeff_mul_X,coeff_C_mul]

/-- For each factor choose one orientation for every index of G. -/
theorem division (hg : G.natDegree < d) (a b : ℂ) :
    ∃ s : Finset ℕ, s ⊆ range (d+1) ∧ s.card = d ∧
      ∀ i < d, max ‖a‖ ‖b‖ * ‖G.coeff i‖ ≤ ∑ j ∈ s, ‖(mulLinear G a b).coeff j‖ := by
  let F := mulLinear G a b
  rcases le_total ‖a‖ ‖b‖ with h|h
  · refine ⟨range d,range_mono (by omega),card_range d,?_⟩
    intro i hi
    rw [max_eq_right h]
    have low (i : ℕ) : ‖b‖ * ‖G.coeff i‖ ≤ ∑ j ∈ range (i+1), ‖F.coeff j‖ := by
      induction i with
      | zero => simp [F,mulLinear]
      | succ i ih =>
        rw [sum_range_succ,← norm_mul]
        have eq : b*G.coeff (i+1) = a*G.coeff i - F.coeff (i+1) := by
          dsimp only [F]
          rw [next]; abel
        rw [eq]
        refine (norm_sub_le ..).trans (add_le_add ?_ le_rfl)
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans ih
    exact (low i).trans (sum_le_sum_of_subset_of_nonneg (range_mono hi)
      (fun _ _ _ => norm_nonneg _))
  · refine ⟨Ico 1 (d+1),?_,by simp,?_⟩
    · intro i hi
      exact mem_range.mpr (mem_Ico.mp hi).2
    intro i hi
    rw [max_eq_left h]
    have high (r i : ℕ) (hr : i+r=d) :
        ‖a‖ * ‖G.coeff i‖ ≤ ∑ j ∈ Ico (i+1) (d+1), ‖F.coeff j‖ := by
      induction r generalizing i with
      | zero =>
        have hh : i=d := by omega
        rw [hh,coeff_eq_zero_of_natDegree_lt hg]
        simp
      | succ r ih =>
        rw [sum_eq_sum_Ico_succ_bot (show i+1 < d+1 by omega),← norm_mul]
        have eq : a*G.coeff i = F.coeff (i+1)+b*G.coeff (i+1) := by
          dsimp only [F]
          rw [next]; abel
        rw [eq]
        refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (ih (i+1) (by omega))
    exact (high (d-i) i (by omega)).trans (sum_le_sum_of_subset_of_nonneg
      (Ico_subset_Ico (by omega) le_rfl) (fun _ _ _ => norm_nonneg _))

theorem division_max (hg : G.natDegree < d) {u : ℝ}
    (hb : ∀ j ≤ d, ‖(mulLinear G a b).coeff j‖ ≤ u) (i : ℕ) (hi : i < d) :
    max ‖a‖ ‖b‖ * ‖G.coeff i‖ ≤ d*u := by
  obtain ⟨s,hs,card,h⟩ := division hg a b
  refine (h i hi).trans ?_
  simpa [card] using (sum_le_sum (s:=s) (fun j hj =>
    hb j (Nat.le_of_lt_succ (mem_range.mp (hs hj)))))

theorem division_two (hg : G.natDegree < d) (a b : ℂ) :
    (max ‖a‖ ‖b‖)^2 * ∑ i ∈ range d, ‖G.coeff i‖^2 ≤
      (d:ℝ)^2 * ∑ j ∈ range (d+1), ‖(mulLinear G a b).coeff j‖^2 := by
  obtain ⟨s,hs,card,h⟩ := division hg a b
  let f (j : ℕ) := ‖(mulLinear G a b).coeff j‖
  have cs : (∑ j ∈ s, f j)^2 ≤ (d:ℝ) * ∑ j ∈ s, f j^2 := by
    simpa [card] using (sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f)
  have hh : ∑ i ∈ range d, (max ‖a‖ ‖b‖ * ‖G.coeff i‖)^2 ≤
      ∑ _i ∈ range d, ((d:ℝ) * ∑ j ∈ range (d+1), f j^2) := by
    refine sum_le_sum fun i hi => ?_
    refine (pow_le_pow_left₀ (by positivity) (h i (mem_range.mp hi)) 2).trans (cs.trans ?_)
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => sq_nonneg _)) (by positivity)
  rw [mul_sum]
  simp only [mul_pow, sum_const, card_range,nsmul_eq_mul] at hh
  rw [sq (d:ℝ), mul_assoc (d:ℝ)]
  exact hh

end
end CertifiedRoots.DyadicRecovery.LiftBlocks
