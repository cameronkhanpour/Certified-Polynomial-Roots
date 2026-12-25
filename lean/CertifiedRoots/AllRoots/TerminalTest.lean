import CertifiedRoots.AllRoots.Readout

/-! The terminal linear test uses the actual refreshed error together
with the chart tolerance. It can inspect only the stored prefix. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Grid
open Polynomial Finset DyadicRecovery DyadicRecovery.Plan DyadicRecovery.Trace Traversal
variable {a : Input} {g d : ℕ} {r : Row}

def linear (v : ℕ → ℂ) (d : ℕ) (e : ℝ) :=
  (∑ i ∈ (range (d+1)).erase 1, components (v i)) + e < Rounds.size (v 1)

def Row.linear (r : Row) (t : ℕ) :=
  1 ≤ r.deg ∧ Grid.linear r.poly.coeff r.deg (↑(t+r.err:ℕ))

lemma linear_mono {x y : ℝ} {v : ℕ → ℂ} (h : linear v d x) (le : y ≤ x) :
    linear v d y := lt_of_le_of_lt (add_le_add le_rfl le) h

lemma linear_of_dominates {v : ℕ → ℂ} {e f : ℝ} (h : Dominates v d e) (low : f ≤ e) :
    linear v d (e+f) := by
  apply linear_mono (x:=e+e) _ (add_le_add le_rfl low)
  unfold Dominates at h
  rw [add_assoc] at h
  exact h

lemma linear_scale (v : ℕ → ℂ) (d B : ℕ) (e : ℝ) :
    linear (values B v) d (side B*e) ↔ linear v d e := by
  have hs := side_pos B
  have peak : Rounds.size (values B v 1) = side B*Rounds.size (v 1) := by
    simp only [values,Rounds.size,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,add_zero,abs_mul,abs_of_pos hs,
      mul_max_of_nonneg _ _ hs.le]
  unfold linear
  rw [peak,show (∑ i ∈ (range (d+1)).erase 1, components (values B v i)) =
      side B*∑ i ∈ (range (d+1)).erase 1, components (v i) by
        rw [mul_sum]; exact sum_congr rfl fun i _ => Shift.positive_scale hs.le _,
      ←mul_add,mul_lt_mul_iff_right₀ hs]

lemma linear_equiv (hp : r.poly.natDegree ≤ r.deg) (hm : 1 ≤ r.deg)
    (hd : r.deg ≤ a.degree g) :
    r.linear (threshold a g) ↔ linear (values (fullBits a g) r.poly.coeff) (a.degree g)
      (err a g+side (fullBits a g)*r.err) := by
  rw [err,←threshold_scale a g,←mul_add,linear_scale,Row.linear,and_iff_right hm,Nat.cast_add]
  have eq : ∑ i ∈ (range (r.deg+1)).erase 1, components (r.poly.coeff i) =
      ∑ i ∈ (range (a.degree g+1)).erase 1, components (r.poly.coeff i) := by
    refine sum_subset (erase_subset_erase _ (range_mono (by omega))) ?_
    intro i hi no
    simp only [mem_erase,mem_range] at hi no
    rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by omega))]
    simp [components]
  unfold linear
  rw [eq]

lemma linear_high {s : State} {V : ℂ[X]} {n : ℕ} {j : Key}
    (H : s.Valid a g n false V n j) (h : s.raw.linear (threshold a g)) :
    s.high a g n false := by
  let z := s.raw.poly.coeff 1
  have p : Rounds.size z ≤ components z := max_le
    (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have low : (threshold a g:ℝ) < Rounds.size z := by
    refine lt_of_le_of_lt ?_ h.2
    rw [Nat.cast_add]
    exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
      (le_add_of_nonneg_left (sum_nonneg (fun _ _ => components_nonneg _)))
  unfold State.high State.sample
  apply (Nat.cast_lt (α:=ℝ)).mp
  rw [Work.Sample.mass_eq (H.row.records _),←side_unit]
  exact (low.trans_le p).trans_le (single_le_sum (f:=fun i => components (s.raw.poly.coeff i))
    (fun _ _ => components_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le (a.degree_bound g).1)))

end CertifiedRoots.AllRoots.Grid
