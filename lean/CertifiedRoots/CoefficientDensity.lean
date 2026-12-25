import Mathlib.Tactic

/-!
# A coefficient density test for every variable scale

The forward list gives the assertion below for radii at most one.
Apply the same result to the reversed list at the reciprocal radius.
-/
noncomputable section
namespace CertifiedRoots.Bounds.CoefficientDensity
open Finset

variable {r : ℝ} {n : ℕ}

/-- Nonnegative cumulative mass stays nonnegative after geometric discounting. -/
theorem abel (a : ℕ → ℝ) (hr : 0 ≤ r) (hu : r ≤ 1)
    (h : ∀ m ≤ n, 0 ≤ ∑ j ∈ range m, a j) :
    r ^ n * (∑ j ∈ range n, a j) ≤ ∑ j ∈ range n, r ^ j * a j := by
  induction n with
  | zero => simp
  | succ k ih =>
    specialize ih (fun m hm => h m (by omega))
    calc
      _ ≤ r ^ k * (∑ j ∈ range (k+1), a j) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr hu (by omega)) (h _ le_rfl)
      _ ≤ _ := by rw [sum_range_succ, sum_range_succ, mul_add]; gcongr

/-- Among sets of k powers the first k have largest sum for a discount. -/
theorem geometric (s : Finset ℕ) (hr : 0 ≤ r) (hu : r ≤ 1) :
    ∑ j ∈ s, r ^ j ≤ ∑ j ∈ range s.card, r ^ j := by
  let k := s.card
  let v : ℕ → ℝ := fun j => max (r ^ j - r ^ k) 0
  have sub : ∑ j ∈ s, v j ≤ ∑ j ∈ range k, v j := by
    have h : ∑ j ∈ s ∩ range k, v j = ∑ j ∈ s, v j := by
      apply sum_subset inter_subset_left
      intro j hj hj'
      have hkj : k ≤ j := by
        by_contra! h
        exact hj' (mem_inter.mpr ⟨hj, mem_range.mpr h⟩)
      exact max_eq_right (sub_nonpos.mpr (pow_le_pow_of_le_one hr hu hkj))
    rw [← h]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => le_max_right _ _)
  have h₁ : ∑ j ∈ s, (r ^ j - r ^ k) ≤ ∑ j ∈ s, v j :=
    sum_le_sum fun _ _ => le_max_left _ _
  have h₂ : ∑ j ∈ range k, v j = ∑ j ∈ range k, (r ^ j - r ^ k) := by
    apply sum_congr rfl
    intro j hj
    exact max_eq_left (sub_nonneg.mpr (pow_le_pow_of_le_one hr hu (mem_range.mp hj).le))
  rw [h₂] at sub
  have total := h₁.trans sub
  simp only [sum_sub_distrib, sum_const, card_range, k] at total
  linarith

/-- From a lower bound on every prefix average and a coefficient cap to an
upper bound for every subset of error entries by an input prefix. -/
theorem subset_bound (s : Finset ℕ) (x e : ℕ → ℝ) {B D K : ℝ}
    (hr : 0 ≤ r) (hu : r ≤ 1) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (cap : ∀ j ∈ s, e j ≤ D * B)
    (mass : ∀ m ≤ s.card, (m : ℝ) * B ≤ K * ∑ j ∈ range m, x j) :
    ∑ j ∈ s, r ^ j * e j ≤ D * K * ∑ j ∈ range s.card, r ^ j * x j := by
  have pos : ∀ m ≤ s.card, 0 ≤ ∑ j ∈ range m, (K * x j - B) := by
    intro m hm
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    exact sub_nonneg.mpr (mass m hm)
  have ha := (mul_nonneg (pow_nonneg hr s.card) (pos _ le_rfl)).trans
    (abel (fun j => K * x j - B) hr hu pos)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, mul_left_comm _ K, ← mul_sum] at ha
  calc
    _ ≤ ∑ j ∈ s, r ^ j * (D * B) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (cap j hj) (pow_nonneg hr j)
    _ = D * ((∑ j ∈ s, r ^ j) * B) := by rw [← sum_mul]; ring
    _ ≤ D * ((∑ j ∈ range s.card, r ^ j) * B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (geometric s hr hu) hB) hD
    _ ≤ _ := by rw [mul_assoc D K]; exact mul_le_mul_of_nonneg_left (sub_nonneg.mp ha) hD

/-- It suffices to pay for the largest covered length at the previous cut. -/
theorem cut {m b l : ℕ} (x : ℕ → ℝ) {B K : ℝ}
    (hx : ∀ j, 0 ≤ x j) (hB : 0 ≤ B) (hK : 0 ≤ K) (h₁ : l ≤ m) (h₂ : m ≤ b)
    (paid : (b : ℝ) * B ≤ K * ∑ j ∈ range l, x j) :
    (m : ℝ) * B ≤ K * ∑ j ∈ range m, x j := by
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h₂ : (m : ℝ) ≤ b) hB).trans
    (paid.trans (mul_le_mul_of_nonneg_left
       (sum_le_sum_of_subset_of_nonneg (range_mono h₁) (fun j _ _ => hx j)) hK))

/-- Conversion from the supplied disk energy bound to the smaller rational
allowance using the geometric tail estimate in BoundsRms. -/
theorem tighten {D g : ℝ} (hd : 0 ≤ D) (h : D ≤ 1/64) (hg : 8 * g^2 ≤ D^2) :
    g ≤ (1-g) * (3 * D / 8) := by
  have le : g ≤ (9/25) * D := by
    by_contra! bad
    nlinarith [mul_pos (sub_pos.mpr bad) (show 0 < g + (9/25)*D by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right le hd]

/-- The two triangular counts for one coefficient and for one test row.
The second maximum uses integrality of the two distances from the middle. -/
theorem spike_count (n j : ℕ) (hj : j ≤ n) :
    j*(j-1) + (n-j)*(n-j+1) ≤ n*(n+1) := by
  rcases j with _|j
  · simp
  · have he : n = (n - (j+1)) + (j+1) := by omega
    have hn := Nat.zero_le (n - (j+1))
    simp only [Nat.add_sub_cancel]
    generalize n - (j+1) = k at *
    subst n
    ring_nf
    omega

theorem test_count (n j : ℕ) (hj : j ≤ n) :
    2*(2*j+1)*(n-j) ≤ n*(n+1) := by
  have he : n = (n-j)+j := by omega
  generalize n-j = k at *
  subst n
  rcases le_or_gt k j with h|h
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
    ring_nf
    omega
  · have hb : k = j+1+(k-(j+1)) := by omega
    generalize k-(j+1) = l at *
    subst k
    ring_nf
    omega

/-- Linear self-bound for the whole path of root perturbations.
M bounds the largest displacement from the initial coefficient row.
g controls the differential, u the motion of the individual factors. -/
theorem path_bound {D g u M P : ℝ} (hd : 0 ≤ D) (h : D ≤ 1/64)
    (hg : 8 * g^2 ≤ D^2) (hu : u ≤ g) (hP : 0 ≤ P)
    (hstep : (1-u)*M ≤ g*(P+M)) : M ≤ (3*D/8)*P := by
  have h1 : g ≤ (9/25) * D := by
    by_contra! bad
    nlinarith [mul_pos (sub_pos.mpr bad) (show 0 < g + (9/25)*D by linarith)]
  have h2 : g ≤ (1-u-g)*(3*D/8) := by
    nlinarith [mul_le_mul_of_nonneg_left (show u+g ≤ (18/25)*D by linarith) hd]
  apply le_of_mul_le_mul_left _ (show 0 < 1-u-g by linarith)
  nlinarith [mul_le_mul_of_nonneg_right h2 hP]

/-- A decreasing row is a positive combination of indicators.
This identity computes the top-k mass of its layers. -/
theorem layer_mass (v : ℕ → ℝ) (n k : ℕ) :
    (∑ h ∈ range n, (min (h+1) k : ℕ) * (v h - v (h+1))) +
      (min n k : ℕ) * v n = ∑ i ∈ range (min n k), v i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    by_cases hn : n < k
    · rw [min_eq_left hn.le] at ih
      rw [min_eq_left hn, sum_range_succ]
      push_cast at ih ⊢
      linarith
    · have hk : k ≤ n := le_of_not_gt hn
      rw [min_eq_right hk] at ih
      rw [min_eq_right (show k ≤ n+1 by omega)]
      linarith

/-- Given the two triangle bounds for every phased indicator, the norm
of the weighted sum of its images is bounded by the top-k mass. -/
theorem layer_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : ℕ → ℝ) (x : ℕ → V) (n k : ℕ) (L : ℝ)
    (hv : ∀ h < n, v (h+1) ≤ v h) (hz : v n = 0)
    (h₁ : ∀ h < n, ‖x h‖ ≤ L * (h+1 : ℕ)) (h₂ : ∀ h < n, ‖x h‖ ≤ L * k) :
    ‖∑ h ∈ range n, (v h - v (h+1)) • x h‖ ≤ L * ∑ i ∈ range (min n k), v i := by
  have hl := layer_mass v n k
  rw [hz, mul_zero, add_zero] at hl
  rw [← hl, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro h hh
  have lt := mem_range.mp hh
  have hb : ‖x h‖ ≤ L * (min (h+1) k : ℕ) := by
    rcases le_total (h+1) k with hk | hk
    · rw [min_eq_left hk]; exact h₁ h lt
    · rw [min_eq_right hk]; exact h₂ h lt
  have hp := sub_nonneg.mpr (hv h lt)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_left hb hp).trans_eq (by ring)

end CertifiedRoots.Bounds.CoefficientDensity
