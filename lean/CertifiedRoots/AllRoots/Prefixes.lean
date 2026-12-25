import CertifiedRoots.AllRoots.Driver

/-! Dyadic partial sums in the two directions. All comparisons in
the scan are integer comparisons. Zero mass forces the degree cap. -/
namespace CertifiedRoots.AllRoots.Prefix
open Finset Polynomial DyadicRecovery.Rows DyadicRecovery.Endpoint

def stop (n j : ℕ) := min (2^(j+1)-1) (n+1)

def mass (x : ℕ → ℕ) (n j : ℕ) := ∑ i ∈ range (min (2^j) (n+1)), x i

def price (x : ℕ → ℕ) (top n j : ℕ) :=
  let t := mass x n j
  if t = 0 then n else (top*stop n j+t-1)/t

def ratio (x : ℕ → ℕ) (top n : ℕ) :=
  min n (max 1 ((range (n.size+1)).sup (price x top n)))

def factor (x : ℕ → ℕ) (top n : ℕ) :=
  max (ratio x top n) (ratio (fun i => x (n-i)) top n)

def ceiling (x : ℕ → ℕ) (n : ℕ) (real : Bool) :=
  let t := (range (n+1)).sup x + 1
  if real then t else (3*t+1)/2

variable {x : ℕ → ℕ} {top n k : ℕ}

lemma exact_sum (hn : n ≤ 2^20) (hx : ∀ i ≤ n, x i < 2^30)
    (s : Finset ℕ) (hs : s ⊆ range (n+1)) : ∑ i ∈ s, x i < 2^51 := by
  have h := sum_le_card_nsmul s x (2^30)
    (fun i hi => (hx i (Nat.le_of_lt_succ (mem_range.mp (hs hi)))).le)
  have := card_le_card hs
  rw [card_range] at this
  rw [smul_eq_mul] at h
  exact h.trans_lt (by omega)

private lemma paid (h : ratio x top n ≤ k) (hk : k < n)
    {j : ℕ} (hj : j ≤ n.size) : stop n j * top ≤ k * mass x n j := by
  have b : price x top n j ≤ k := by
    have hu : price x top n j ≤ (range (n.size+1)).sup (price x top n) :=
      le_sup (mem_range.mpr (by omega))
    unfold ratio at h; omega
  simp only [price] at b
  split at b
  · omega
  next nz =>
    have lt := (Nat.div_lt_iff_lt_mul (by omega : 0 < mass x n j)).mp (Nat.lt_succ_of_le b)
    rw [Nat.succ_mul,Nat.mul_comm top] at lt
    omega

theorem all_lengths (h : ratio x top n ≤ k) (hk : k < n)
    (m : ℕ) (hm : m ≤ n+1) : m*top ≤ k * ∑ i ∈ range m, x i := by
  by_cases zero : m = 0
  · simp [zero]
  let j := m.size-1
  have pos := Nat.size_pos.mpr (show 0 < m by omega)
  have low : 2^j ≤ m := Nat.lt_size.mp (by unfold j; omega)
  have high : m ≤ 2^(j+1)-1 := by
    rw [show j+1=m.size by unfold j; omega]
    have := Nat.lt_size_self m; omega
  have topbit : j ≤ n.size := by
    have : 2^j ≤ 2^n.size := by have := Nat.lt_size_self n; omega
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp this
  have pa := paid h hk topbit
  refine (Nat.mul_le_mul_right top (le_min high hm)).trans (pa.trans ?_)
  exact Nat.mul_le_mul_left k (sum_le_sum_of_subset
    (range_mono ((min_le_left _ _).trans low)))

noncomputable section
variable {p q : ℂ[X]} {ε E u : ℝ}

private lemma to_real (h : ratio x top n ≤ k) (hk : k < n)
    (v : ℕ → ℂ) (hu : 0 ≤ u) (lo : ∀ i ≤ n, u*x i ≤ ‖v i‖)
    (m : ℕ) (hm : m ≤ n+1) :
    (m:ℝ)*(u*top) ≤ k * ∑ i ∈ range m, ‖v i‖ := by
  have pa : (m:ℝ)*top ≤ k * ∑ i ∈ range m, (x i:ℝ) := by
    exact_mod_cast all_lengths h hk m hm
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left pa hu).trans ?_
  rw [mul_left_comm,mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i hi =>
    lo _ (by have := mem_range.mp hi; omega)) (by positivity)

lemma envelope_cap (he : 0 ≤ E) (lead : q.coeff n = p.coeff n)
    (b : ∀ R, 0 < R → ∀ i < n, ∃ j ≤ n, wt R (q-p) i ≤ E * wt R p j)
    (hi : ∀ i ≤ n, ‖p.coeff i‖ ≤ u*top) (hu : 0 ≤ u) :
    ∀ i ≤ n, ‖(q-p).coeff i‖ ≤ E*(u*top) := by
  intro i hi'
  rcases hi'.eq_or_lt with rfl|lt
  · simp only [coeff_sub,lead,sub_self,norm_zero]; positivity
  obtain ⟨j,hj,h⟩ := b 1 one_pos i lt
  simp only [wt,one_pow,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hi _ hj) he)

theorem test (he : 0 ≤ E) (lead : q.coeff n = p.coeff n)
    (b : ∀ R, 0 < R → ∀ i < n, ∃ j ≤ n, wt R (q-p) i ≤ E * wt R p j)
    (hu : 0 ≤ u) (lo : ∀ i ≤ n, u*x i ≤ ‖p.coeff i‖)
    (hi : ∀ i ≤ n, ‖p.coeff i‖ ≤ u*top) (budget : E * factor x top n ≤ ε) :
    Test n p q ε := by
  by_cases cap : n ≤ factor x top n
  · exact .universal he lead b (by rw [mul_comm]; exact
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr cap) he).trans budget)
  have hk := lt_of_not_ge cap
  exact .density (by positivity) he (envelope_cap he lead b hi hu)
    (to_real (le_max_left ..) hk p.coeff hu lo)
    (to_real (le_max_right ..) hk (fun i => p.coeff (n-i)) hu (fun _ _ => lo _ (by omega))) budget

theorem scaled (hu : 0 < u) (real : Bool)
    (hr : real = true → ∀ i ≤ n, (p.coeff i).im = 0)
    (hx : ∀ i ≤ n, x i = ⌊peak (p.coeff i)/u⌋₊) :
    (∀ i ≤ n, u*x i ≤ ‖p.coeff i‖) ∧
    (∀ i ≤ n, ‖p.coeff i‖ ≤ u*ceiling x n real) := by
  have hn (z : ℂ) : 0 ≤ peak z := (abs_nonneg _).trans (le_max_left ..)
  constructor
  · intro i hi
    rw [hx i hi,mul_comm]
    exact ((le_div_iff₀ hu).mp (Nat.floor_le (div_nonneg (hn _) hu.le))).trans
      (max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _))
  intro i hi
  let t := (range (n+1)).sup x + 1
  have h : peak (p.coeff i) ≤ u*t := by
    rw [mul_comm,← div_le_iff₀ hu]
    refine (Nat.lt_floor_add_one _).le.trans ?_
    rw [← hx i hi]
    exact_mod_cast Nat.succ_le_succ (show x i ≤ (range (n+1)).sup x from
      le_sup (mem_range.mpr (by omega)))
  cases real
  · have ht : 3*(t:ℝ) ≤ 2*ceiling x n false := by
      exact_mod_cast (show 3*t ≤ 2*ceiling x n false by simp [ceiling,t]; omega)
    have hp : 2/3*‖p.coeff i‖ ≤ peak (p.coeff i) := DyadicRecovery.components_peak _
    linarith [mul_le_mul_of_nonneg_left ht hu.le]
  · change ‖p.coeff i‖ ≤ u*t
    have b := Complex.norm_le_abs_re_add_abs_im (p.coeff i)
    rw [hr rfl i hi,abs_zero,add_zero] at b
    exact b.trans ((le_max_left ..).trans h)

end
end CertifiedRoots.AllRoots.Prefix
