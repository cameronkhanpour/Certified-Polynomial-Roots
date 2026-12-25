import CertifiedRoots.DyadicRecovery.Largest
import CertifiedRoots.BoundsAdjacent


/-! Threshold formulation of the all-scale certificate. The two vectors
are indexed by coefficient number. No distinctness or ordering is used. -/
noncomputable section
namespace CertifiedRoots.AllRoots

open Finset Polynomial DyadicRecovery DyadicRecovery.Rows

def excess (n : ℕ) (x : ℕ → ℝ) (t : ℝ) :=
  ∑ i ∈ range (n+1), max (x i - t) 0

def Stable (n : ℕ) (p q : ℂ[X]) (ε : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ t : ℝ, 0 ≤ t →
    excess n (wt R (q-p)) t ≤ excess n (fun i => ε * wt R p i) t

variable {n : ℕ} {p q : ℂ[X]} {ε R : ℝ}

theorem enough {x y : ℕ → ℝ} {t : ℝ}
    (h : ∀ s ⊆ range (n+1), ∑ i ∈ s, x i ≤ s.card * t + excess n y t) :
    excess n x t ≤ excess n y t := by
  let s := (range (n+1)).filter (fun i => t < x i)
  have hs : s ⊆ range (n+1) := filter_subset _ _
  have e : excess n x t = (∑ i ∈ s, x i) - s.card * t := by
    unfold excess
    rw [← sum_subset hs]
    · rw [sum_congr rfl (show ∀ i ∈ s, max (x i - t) 0 = x i - t from
        fun i hi => max_eq_left (sub_nonneg.mpr (mem_filter.mp hi).2.le)),
        sum_sub_distrib, sum_const, nsmul_eq_mul]
    · intro i hi he
      exact max_eq_right (sub_nonpos.mpr (le_of_not_gt fun a => he (mem_filter.mpr ⟨hi,a⟩)))
  rw [e]
  linarith [h s hs]

theorem pay {x : ℕ → ℝ} {s : Finset ℕ} (hs : s ⊆ range (n+1)) (t : ℝ) :
    ∑ i ∈ s, x i ≤ s.card * t + excess n x t := by
  calc
    _ ≤ ∑ i ∈ s, (t + max (x i-t) 0) := by
      apply sum_le_sum
      intro i _
      linarith [le_max_left (x i-t) (0:ℝ)]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => le_max_right _ _)

theorem of_control {η : ℝ} (he : 0 < ε)
    (h : ∀ R, 0 < R → Control n R p q η ε) : Stable n p q ε := by
  intro R hR t ht
  apply enough
  intro s hs
  refine ((h R hR).partial_sum hs (t/ε)).trans (le_of_eq ?_)
  unfold cap excess
  rw [mul_add,mul_left_comm ε, mul_div_cancel₀ _ he.ne',mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [mul_max_of_nonneg _ _ he.le, mul_sub, mul_zero, mul_div_cancel₀ _ he.ne']

theorem Stable.top (h : Stable n p q ε) (he : 0 ≤ ε) (hr : 0 < R)
    {s a : Finset ℕ} (hs : s ⊆ range (n+1)) (ha : a ⊆ range (n+1))
    (eq : s.card = a.card) {c : ℝ} (hc : 0 ≤ c)
    (high : ∀ i ∈ a, c ≤ wt R p i)
    (low : ∀ i ∈ range (n+1), i ∉ a → wt R p i ≤ c) :
    ∑ i ∈ s, wt R (q-p) i ≤ ε * ∑ i ∈ a, wt R p i := by
  refine (pay hs (x:=wt R (q-p)) (ε*c)).trans ?_
  refine (add_le_add le_rfl (h R hr _ (mul_nonneg he hc))).trans (le_of_eq ?_)
  rw [eq, ← cap_exact ha high low]
  unfold excess cap
  rw [mul_add,mul_left_comm ε, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [mul_max_of_nonneg _ _ he, mul_sub, mul_zero]

/-- The tropical criterion in its radius form, including zero coefficients. -/
theorem Stable.envelope (h : Stable n p q ε) (he : 0 ≤ ε) (hr : 0 < R)
    {B : ℝ} (hb : 0 ≤ B) (bound : ∀ i ≤ n, wt R p i ≤ B)
    (j : ℕ) (hj : j ≤ n) : wt R (q-p) j ≤ ε * B := by
  have zero : excess n (fun i => ε * wt R p i) (ε*B) = 0 := by
    apply sum_eq_zero
    intro i hi
    exact max_eq_right (sub_nonpos.mpr (mul_le_mul_of_nonneg_left
      (bound i (Nat.le_of_lt_succ (mem_range.mp hi))) he))
  have t := pay (s:={j}) (n:=n) (x:=wt R (q-p))
    (singleton_subset_iff.mpr (mem_range.mpr (by omega))) (ε*B)
  rw [sum_singleton,card_singleton,Nat.cast_one,one_mul] at t
  linarith [h R hr _ (mul_nonneg he hb)]

private theorem area {u B : ℝ} (hu : 0 ≤ u) (hb : u ≤ B) :
    (∫ t in (0:ℝ)..B, max (u-t) 0) = u^2/2 := by
  have cont : Continuous (fun t : ℝ => max (u-t) 0) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (cont.intervalIntegrable 0 u) (cont.intervalIntegrable u B)]
  have a : (∫ t in (0:ℝ)..u, max (u-t) 0) = ∫ t in (0:ℝ)..u, u-t := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hu]
    exact fun t ht => max_eq_left (sub_nonneg.mpr ht.2)
  have b : (∫ t in u..B, max (u-t) 0) = ∫ _ in u..B, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hb]
    exact fun t ht => max_eq_right (sub_nonpos.mpr ht.1)
  have primitive : (∫ t in (0:ℝ)..u, t) = u^2/2-0^2/2 := by
    have h : (∫ t in (0:ℝ)..u, 2*t) = u^2-0^2 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f:=fun t : ℝ => t^2) (f':=fun t => 2*t) ?_
        ((continuous_const.mul continuous_id).intervalIntegrable ..)
      intro t _
      simpa using hasDerivAt_pow 2 t
    rw [intervalIntegral.integral_const_mul] at h
    linarith
  rw [a,b,intervalIntegral.integral_sub (f:=fun _ => u) (g:=fun t : ℝ => t)
    (continuous_const.intervalIntegrable ..)
    (continuous_id.intervalIntegrable ..), primitive,
    intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp
  ring

theorem squares {x y : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (h : ∀ t, 0 ≤ t → excess n x t ≤ excess n y t) :
    ∑ i ∈ range (n+1), (x i)^2 ≤ ∑ i ∈ range (n+1), (y i)^2 := by
  let B := ∑ i ∈ range (n+1), (x i+y i)
  have b : 0 ≤ B := sum_nonneg (fun i _ => add_nonneg (hx i) (hy i))
  have b' (i) (hi : i ∈ range (n+1)) : x i+y i ≤ B :=
    single_le_sum (fun j _ => add_nonneg (hx j) (hy j)) hi
  have ct (f : ℕ → ℝ) : Continuous (excess n f) := by unfold excess; fun_prop
  have eq (f : ℕ → ℝ) (hf : ∀ i ∈ range (n+1), 0 ≤ f i ∧ f i ≤ B) :
      (∫ t in (0:ℝ)..B, excess n f t) = (∑ i ∈ range (n+1), (f i)^2) / 2 := by
    unfold excess
    rw [intervalIntegral.integral_finsetSum (f:=fun i t => max (f i-t) 0)
      (fun i _ => (show Continuous (fun t : ℝ => max (f i-t) 0) by fun_prop).intervalIntegrable ..),
      Finset.sum_div]
    exact sum_congr rfl fun i hi => area (hf i hi).1 (hf i hi).2
  have le := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) b
    ((ct x).intervalIntegrable 0 B) ((ct y).intervalIntegrable 0 B) (fun t ht => h t ht.1)
  rw [eq x (fun i hi => ⟨hx i, by linarith [b' i hi,hy i]⟩),
      eq y (fun i hi => ⟨hy i, by linarith [b' i hi,hx i]⟩)] at le
  linarith

theorem Stable.normwise (h : Stable n p q ε) (he : 0 ≤ ε) :
    two n (q-p) ≤ ε * two n p := by
  have le := squares (fun i => pos (R:=1) one_pos (q-p) i)
    (fun i => mul_nonneg he (pos (R:=1) one_pos p i)) (h 1 one_pos)
  simp only [wt,one_pow,mul_one,mul_pow,← mul_sum] at le
  apply le_of_sq_le_sq _ (mul_nonneg he (two_nonneg _ _))
  rw [mul_pow,two_sq,two_sq]
  exact le

private theorem shift_excess (l : ℕ) (hr : 0 < R) (a : ℝ) (t : ℝ) (ht : 0 ≤ t) :
    excess (n+l) (fun i => a * wt R (X^l*p) i) t =
      R^l * excess n (fun i => a * wt R p i) (t / R^l) := by
  unfold excess
  rw [show n+l+1 = l+(n+1) by omega, sum_range_add]
  have hz : ∑ i ∈ range l, max (a * wt R (X^l*p) i - t) 0 = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [wt,coeff_X_pow_mul',not_le.mpr (mem_range.mp hi),max_eq_right (neg_nonpos.mpr ht)]
  rw [hz,zero_add,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_max_of_nonneg _ _ (pow_nonneg hr.le l), mul_sub,
    mul_div_cancel₀ _ (pow_pos hr l).ne',mul_zero]
  unfold wt
  dsimp only
  rw [add_comm l i, coeff_X_pow_mul,pow_add]
  congr 1
  ring

theorem Stable.origin (h : Stable n p q ε) (l : ℕ) :
    Stable (n+l) (X^l*p) (X^l*q) ε := by
  intro R hr t ht
  have lft := shift_excess (n:=n) (p:=q-p) l hr 1 t ht
  simp only [one_mul] at lft
  rw [← mul_sub, lft, shift_excess l hr ε t ht]
  exact mul_le_mul_of_nonneg_left (h R hr _ (div_nonneg ht (pow_nonneg hr.le _))) (pow_nonneg hr.le _)

end CertifiedRoots.AllRoots
