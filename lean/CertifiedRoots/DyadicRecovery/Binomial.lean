import CertifiedRoots.DyadicRecovery.RingMass

/-!
# Shorter models chosen by the rounded binomial test

The test uses an integer ceiling at *every* order. The exact series
past acceptance still has a geometric tail, even though the rounded
integer terms can all remain equal to one.
-/

namespace CertifiedRoots.DyadicRecovery.Ring

open Finset

noncomputable def term (K σ j : ℕ) : ℝ :=
  K.choose j * (2/(3*(σ:ℝ)))^j

def raised (K σ A : ℕ) : ℕ → ℕ
  | 0 => 2^A
  | j+1 =>
    let den := 3*σ*(j+1)
    (raised K σ A j * (2*(K-j)) + den - 1) / den

lemma up {x y : ℕ} (hy : 0 < y) : x ≤ ((x+y-1)/y)*y := by
  have h := Nat.div_add_mod (x+y-1) y
  have u := Nat.mod_lt (x+y-1) hy
  rw [Nat.mul_comm _ y]
  omega

lemma term_nonneg (K σ j : ℕ) : 0 ≤ term K σ j := by unfold term; positivity

lemma recurrence (K σ j : ℕ) (hs : 0 < σ) :
    term K σ (j+1) * (↑(3*σ*(j+1):ℕ) : ℝ) =
    term K σ j * (↑(2*(K-j):ℕ) : ℝ) := by
  have h : (↑(K.choose (j+1)) : ℝ) * ((j:ℝ)+1) = ↑(K.choose j)*↑(K-j : ℕ) := by
    exact_mod_cast Nat.choose_succ_right_eq K j
  unfold term
  rw [pow_succ]
  push_cast
  have hσ : (σ:ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination h

lemma rounded_bound (K σ A j : ℕ) (hs : 0 < σ) :
    (2:ℝ)^A * term K σ j ≤ raised K σ A j := by
  induction j with
  | zero => simp [term,raised]
  | succ j ih =>
    have hd : 0 < 3*σ*(j+1) := by positivity
    have hu : raised K σ A j * (2*(K-j)) ≤ raised K σ A (j+1) * (3*σ*(j+1)) := up hd
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < ↑(3*σ*(j+1):ℕ))
    rw [mul_assoc,recurrence K σ j hs,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ih (Nat.cast_nonneg _)).trans (by exact_mod_cast hu)

lemma geometrical {K σ m j : ℕ} (hs : 0 < σ) (hj : m ≤ j)
    (hr : 2*(2*(K-m)) ≤ 3*σ*(m+1)) :
    term K σ j ≤ 2*(term K σ j-term K σ (j+1)) := by
  have h : 2*(2*(K-j)) ≤ 3*σ*(j+1) :=
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_left hj K))).trans
      (hr.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hj)))
  have hh : 2*(↑(2*(K-j):ℕ) : ℝ) ≤ (↑(3*σ*(j+1):ℕ) : ℝ) := by exact_mod_cast h
  have hu : 2*term K σ (j+1) ≤ term K σ j := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < ↑(3*σ*(j+1):ℕ))
    rw [mul_assoc,recurrence K σ j hs,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hh (term_nonneg _ _ _)
  linarith

lemma telescope (v : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range n, (v j-v (j+1)) = v 0-v n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

theorem short_mass {K σ A m d : ℕ} (hs : 0 < σ) (hm : m ≤ d) (hd : d ≤ K)
    (ht : raised K σ A (m+1) ≤ 1) (hr : 2*(2*(K-m)) ≤ 3*σ*(m+1)) :
    ∑ j ∈ range (K+1) \ range (d+1), term K σ j ≤ 2/(2:ℝ)^A := by
  have hp : term K σ (m+1) ≤ 1/2^A := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (rounded_bound _ _ _ _ hs).trans (by exact_mod_cast ht)
  let S := range (K+1) \ range (m+1)
  have hsub : range (K+1) \ range (d+1) ⊆ S := by
    intro i
    simp [S]
    omega
  have he : (∑ j ∈ S, (term K σ j-term K σ (j+1))) =
      term K σ (m+1)-term K σ (K+1) := by
    have h := sum_sdiff (f := fun j => term K σ j-term K σ (j+1))
      (range_mono (Nat.succ_le_succ (hm.trans hd)))
    rw [telescope,telescope] at h
    unfold S
    linarith
  calc
    _ ≤ ∑ j ∈ S, term K σ j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => term_nonneg _ _ _)
    _ ≤ ∑ j ∈ S, 2*(term K σ j-term K σ (j+1)) :=
      Finset.sum_le_sum fun j hj => geometrical hs (by simp [S] at hj; omega) hr
    _ ≤ _ := by
      rw [← Finset.mul_sum,he,show 2/(2:ℝ)^A = 2*(1/2^A) by ring]
      linarith [term_nonneg K σ (K+1)]

/-- The binomial majorant controls the true complex Taylor coefficient
at every order. In particular it allows exact cancellation. -/
theorem short_term {σ K : ℕ} (a : ℕ → ℂ) (r z : ℂ)
    (hr : ‖r‖ ≤ 1) (hz : ‖z‖ ≤ 2/3) (j : ℕ) :
    ‖jet a K r (1/σ) j * z^j‖ ≤
      (∑ i ∈ range (K+1), ‖a i‖) * term K σ j := by
  rw [norm_mul,norm_pow,Finset.sum_mul]
  unfold jet
  refine (mul_le_mul_of_nonneg_right (norm_sum_le ..) (by positivity : 0 ≤ ‖z‖^j)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hc : (↑(i.choose j):ℝ) ≤ K.choose j := by
    exact_mod_cast Nat.choose_le_choose j (Nat.le_of_lt_succ (mem_range.mp hi))
  simp only [norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/σ)]
  have h : ‖r‖^(i-j) ≤ 1 := pow_le_one₀ (norm_nonneg _) hr
  calc
    _ ≤ ‖a i‖ * (((1:ℝ)/σ)^j * 1 * (K.choose j:ℝ)) * (2/3:ℝ)^j := by gcongr
    _ = _ := by
      unfold term
      rw [show (2:ℝ)/(3*σ) = 1/σ * (2/3) by ring, mul_pow]
      ring

end CertifiedRoots.DyadicRecovery.Ring
