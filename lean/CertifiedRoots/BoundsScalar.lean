import Mathlib.Tactic

/-! Algebraic and error lemmas for additive root orbits and localized grids. -/
noncomputable section
namespace CertifiedRoots.Bounds.Scalar
open Finset

/-- Entries beyond the retained order are initialized to zero. -/
def emission (x : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, j => x j
  | t+1, j => emission x t j + emission x t (j+1)

/-- Ascending in-place updates have exactly this forward-difference formula. -/
theorem binomial (x : ℕ → ℂ) (t j : ℕ) :
    emission x t j = ∑ i ∈ range (t+1), (t.choose i : ℂ) * x (j+i) := by
  induction t generalizing j with
  | zero => simp [emission]
  | succ t ih =>
    rw [emission, ih j, ih (j+1), sum_range_succ' (n := t+1)
      (f := fun i => ((t+1).choose i : ℂ) * x (j+i))]
    simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib,
      Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero]
    have he : ∑ i ∈ range (t+1), (t.choose (i+1) : ℂ) * x (j+(i+1)) + x j =
        ∑ i ∈ range (t+1), (t.choose i : ℂ) * x (j+i) := by
      have hv := sum_range_succ' (n := t+1) (f := fun i => (t.choose i : ℂ) * x (j+i))
      rw [sum_range_succ] at hv
      simpa [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self t)] using hv.symm
    simp_rw [show ∀ i, j+1+i = j+(i+1) from fun i => by omega]
    rw [← he]
    ring

/-- Propagate a common bound on the absolute seed errors. -/
theorem seed_mass (x y : ℕ → ℂ) (d t : ℕ) (e : ℝ)
    (h : ∀ j, ‖x j - y j‖ ≤ if j < d then e else 0) :
    ‖emission x t 0 - emission y t 0‖ ≤
      (∑ i ∈ range (t+1), (t.choose i : ℝ) * (if i < d then e else 0)) := by
  rw [binomial, binomial, ← sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun i _ => ?_)
  rw [← mul_sub, norm_mul, Complex.norm_natCast, zero_add]
  exact mul_le_mul_of_nonneg_left (h i) (by positivity)

/-- One rounded anchor jump per chunk, in units of the dyadic mesh. -/
theorem jump (e : ℕ → ℝ) (start : e 0 ≤ 2)
    (step : ∀ i, e (i+1) ≤ e i + 7) (j : ℕ) :
    e j ≤ 2 + 7 * (j : ℝ) := by
  induction j with
  | zero => simpa using start
  | succ j ih => push_cast; linarith [step j]

/-- Combine the two tensor factors and the subsequent displacement. -/
theorem closure (u : ℝ) (hu : 0 ≤ u) (hs : u ≤ 1) :
    (1+u/8)^2 * (1+u/64) - 1 ≤ u/2 := by
  have h2 : u^2 ≤ u := by nlinarith
  have h3 : u^3 ≤ u := by nlinarith [mul_le_mul_of_nonneg_right h2 hu]
  linarith

/-- A scaled nonnegative error matrix with row and column sums bounded by D
    contracts every top-k sum up to D. Use a as input moduli, s as chosen
    output slots and z as the input kth largest entry. -/
theorem localized {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (s : Finset ι)
    (a : ι → ℝ) (D z : ℝ) (hz : 0 ≤ z)
    (hA : ∀ i j, 0 ≤ A i j)
    (hr : ∀ i, ∑ j, A i j ≤ D) (hc : ∀ j, ∑ i, A i j ≤ D) :
    (∑ i ∈ s, ∑ j, A i j * a j) ≤
      D * (s.card * z + ∑ j, max (a j - z) 0) := by
  classical
  calc
    _ ≤ ∑ i ∈ s, ∑ j, (A i j * z + A i j * max (a j - z) 0) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith [le_max_left (a j - z) 0]) (hA i j)
    _ = (∑ i ∈ s, (∑ j, A i j) * z) +
        ∑ j, (∑ i ∈ s, A i j) * max (a j - z) 0 := by
      simp_rw [sum_add_distrib, sum_mul]
      rw [sum_comm (s := s) (t := univ) (f := fun i j => A i j * max (a j - z) 0)]
    _ ≤ (∑ _i ∈ s, D*z) + ∑ j, D * max (a j - z) 0 := by
      refine add_le_add (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hr i) hz)
        (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (le_max_right _ _))
      exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ s)
        (fun i _ _ => hA i j)) (hc j)
    _ = _ := by rw [sum_const, nsmul_eq_mul, ← mul_sum]; ring

end CertifiedRoots.Bounds.Scalar
