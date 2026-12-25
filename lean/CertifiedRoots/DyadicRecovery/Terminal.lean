import CertifiedRoots.DyadicRecovery

/-!
# Margins for the terminal tests and the short integer search

These lemmas verify the scalar comparisons for the terminal tests. In particular the conclusion of
`final_linear` is strict even at the lower limit of the derivative and
with the extra errors of a truncated translation. The derivative,
Taylor and covering estimates are separate mathematical arguments.
-/

namespace CertifiedRoots.DyadicRecovery


/-- Five levels give radius 32. The child center is within 23/64 of
the ancestor radius. A critical point outside that radius is at least
41/2 child radii from this center. -/
theorem ancestor_clearance {t : ℝ} (h : t ≤ 23/64) :
    41/2 ≤ 32*(1-t) := by linarith

/-- Radial comparison of the smallest possible distance on a square
with the coefficient majorant on its enclosing half disk. -/
theorem ancestor_ratio {x : ℝ} (h : 41/2 ≤ x) :
    23/24 ≤ (x-3/8)/(x+1/2) := by
  rw [le_div_iff₀ (show 0 < x+1/2 by linarith)]
  linarith

theorem ancestor_power (d u : ℕ) (h : d ≤ 16*u) :
    (1/2:ℝ)^u ≤ (23/24:ℝ)^d := by
  calc
    (1/2:ℝ)^u ≤ ((23/24:ℝ)^16)^u := by
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (23/24:ℝ)^(16*u) := (pow_mul _ _ _).symm
    _ ≤ (23/24:ℝ)^d := pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-- Integer arithmetic for the reduced local degree in a nonfull chart.
X is the accuracy with zero derivative loss plus the analytic height
and twelve guard bits. The recomputed accuracy increases by 4u. -/
theorem ring_degree (X d u : ℕ) (hu : u = (d+15)/16)
    (hd : d = (12*(X+4)+10)/11) : 6*(X+4*u) ≤ 7*d := by
  omega

theorem tail_ratio : (4/9:ℝ)^6 < (1/2:ℝ)^7 := by norm_num

theorem clearing_multipliers :
    (17/16:ℝ)^10 < 2 ∧ (16/15:ℝ)^10 < 2 := by norm_num

/-- A near critical point of the ancestor is within 524 current
radii, so centers with spacing R/2 have at most 2097 slots per axis. -/
theorem ancestor_near {t : ℝ} (h : t ≤ 23/64) :
    32*(16+t) < 524 := by linarith

/-- The ancestor test and the extra short traversal quota fit into
the per-level bound, including four children of each deferred split. -/
theorem deferred_budget (d active delayed : ℕ)
    (ha : active ≤ 2097^2*d) (hb : delayed ≤ 128*d) :
    4*(active+delayed) ≤ 2^25*d := by omega

/-- A single uniform error allowance for every discarded derivative
coefficient on a covered square, independent of the original degree. -/
theorem derivative_weight (j : ℕ) : ((j:ℝ)+1)*(3/4:ℝ)^j ≤ 27/16 := by
  by_cases h : j ≤ 2
  · interval_cases j <;> norm_num
  · have hj : 3 ≤ j := by omega
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      specialize ih (by omega)
      have h : (3:ℝ) ≤ k := by exact_mod_cast hk
      rw [Nat.cast_succ, pow_succ]
      have H : ((k:ℝ)+1+1)*(3/4) ≤ (k:ℝ)+1 := by linarith
      linarith [mul_le_mul_of_nonneg_right H (show 0 ≤ (3/4:ℝ)^k by positivity)]

theorem discarded_derivative {e : ℕ → ℝ} (d : ℕ) (h : ∀ j, 0 ≤ e j) :
    ∑ j ∈ Finset.range d, e j * ((j:ℝ)+1)*(3/4:ℝ)^j ≤
      2 * ∑ j ∈ Finset.range d, e j := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  linarith [mul_le_mul_of_nonneg_left (derivative_weight j) (h j), h j]

/-- The selector's danger interval cannot jump over an index.
In fact the five positions recorded in `_exclusions` have slack. -/
theorem blocked_index {r x a : ℝ} {i : ℤ} (hr : 0 < r)
    (hvar : |x-a| ≤ r/4) (hnear : |a+(i:ℝ)*r| ≤ r/8) :
    ⌊-x/r⌋-2 ≤ i ∧ i ≤ ⌊-x/r⌋+2 := by
  obtain ⟨ha,hb⟩ := abs_le.mp hvar
  obtain ⟨hc,hd⟩ := abs_le.mp hnear
  have hlo : (i:ℝ)-1 ≤ -x/r := by
    rw [le_div_iff₀ hr]
    linarith
  have hhi : -x/r < (i:ℝ)+1 := by
    rw [div_lt_iff₀ hr]
    linarith
  have h₁ : i-1 ≤ ⌊-x/r⌋ := Int.le_floor.mpr (by push_cast; exact hlo)
  have h₂ : ⌊-x/r⌋ < i+1 := Int.floor_lt.mpr (by push_cast; exact hhi)
  omega

/-- The parameter used in the other orientation has the specified
effect on both the value and the derivative. -/
theorem later_effect {J τ T : ℕ} {z : ℝ} (hz : z ≤ 1/2^(J+τ+T+6)) :
    z * 2^τ * 2^T ≤ 1 / (2:ℝ)^(J+6) := by
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hz (show 0 ≤ (2:ℝ)^τ by positivity)) (by positivity))
  rw [show J+τ+T+6 = (J+6)+τ+T by omega, pow_add, pow_add]
  apply le_of_eq
  field_simp

/-- Error propagation on one path, even if some levels are rebuilt
from an ancestor after an inconclusive cheap test. -/
theorem path_error {e : ℕ → ℝ} {charge : ℝ}
    (hinit : e 0 ≤ charge) (h : ∀ i, e (i+1) ≤ e i + charge) (k : ℕ) :
    e k ≤ ((k:ℝ)+1)*charge := by
  induction k with
  | zero => simpa using hinit
  | succ j ih =>
    rw [Nat.cast_succ]
    linarith [h j]

/-- The binomial tail from the larger disk costs less than one unit
for both short initializations. -/
theorem short_tail (r : ℕ) (hr : 1 ≤ r) :
    2^(44+18) < (2:ℕ)^65 ∧
    2^(112+18) < (2:ℕ)^(r*(130/r+1)) := by
  refine ⟨by decide, Nat.pow_lt_pow_right (by decide) ?_⟩
  have H := Nat.mod_add_div 130 r
  have S := Nat.mod_lt 130 (show 0 < r from hr)
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- The working precisions give quantitative bounds for the model
and curvature errors relative to the linear term. -/
theorem linear_slack {m J C T : ℕ} {α : ℝ}
    (hs : J+C+24 ≤ m) (ht : T+6 ≤ m) (ha : 1/(2:ℝ)^J ≤ α) :
    let h := 1/(2:ℝ)^m
    let ξ := 1/(2:ℝ)^(m+J+20)
    2^C*h^2 ≤ (α*h)/2^24 ∧ ξ ≤ (α*h)/2^20 ∧ 2^(T+6)*h*ξ ≤ ξ := by
  intro h ξ
  have hh : 0 < h := by unfold h; positivity
  have hc : 2^C*h ≤ α/2^24 := by
    apply le_trans _ (div_le_div_of_nonneg_right ha (by positivity))
    have hs' : (2:ℝ)^(J+C+24) ≤ 2^m :=
      pow_le_pow_right₀ (by norm_num) hs
    rw [pow_add, pow_add] at hs'
    unfold h
    field_simp
    linarith
  refine ⟨?_,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right hc hh.le]
  · apply le_trans _ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha hh.le) (by positivity))
    unfold ξ h
    rw [pow_add,pow_add]
    apply le_of_eq
    field_simp
  · apply mul_le_of_le_one_left (show 0 ≤ ξ by unfold ξ; positivity)
    unfold h
    rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) ht

/-- After transporting the coefficient enclosures to the final cell
the measured dominant term exceeds the tested remainder by A/10.
Here A is the true local derivative times h. The hypotheses use the
weaker rational bounds √2/4 < 3/8 and √2 < 3/2. -/
theorem final_linear {A Q ξ d e slope rest : ℝ}
    (ha : 0 < A) (hq : Q ≤ A/2^24) (hx : ξ ≤ A/2^20)
    (hd : d ≤ ξ) (he : e ≤ ξ)
    (h1 : (2/3)*(A-Q-d)-e ≤ slope)
    (h0 : rest ≤ (3/2)*(3*A/8+Q+ξ+8*Q)+e) :
    rest+e+ξ+A/10 < slope := by
  linarith

/-- The actual bit counts imply the whole-list perturbation bound.
The conservative radius here is larger than the converted-center
radius used by the terminal algorithm. -/
theorem terminal_whole_list {b B T n : ℕ}
    (ht : n < 2^T) (hB : b+2*T+2 ≤ B) :
    (1+1/(2:ℝ)^(b+3))*(1+n*(1/(2:ℝ)^B))^n-1 < 1/(2:ℝ)^b := by
  apply whole_list n (by positivity)
  · rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  · positivity
  · positivity
  · rw [pow_add]
    field_simp
    norm_num
  · have h : (n:ℝ) ≤ 2^T := by exact_mod_cast ht.le
    have h' : (2:ℝ)^(b+2*T+2) ≤ 2^B :=
      pow_le_pow_right₀ (by norm_num) hB
    rw [pow_add, pow_add, mul_comm 2 T, pow_mul] at h'
    calc
      _ ≤ ((2:ℝ)^T)^2*(1/2^B) := by gcongr
      _ ≤ _ := by
        field_simp
        linarith

end CertifiedRoots.DyadicRecovery
