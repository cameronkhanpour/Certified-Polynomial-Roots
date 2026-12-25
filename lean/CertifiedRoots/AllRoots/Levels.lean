import CertifiedRoots.AllRoots.Probes

/-! Translation work in one chart. We charge each full-level jump
once per visited starting cell, with the full stride even at the end. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Work
open Finset DyadicRecovery.Plan Traversal
open scoped Classical
variable {a : Input} {g m : ℕ}

lemma size_power {n : ℕ} (hn : 0 < n) : 2^n.size ≤ 2*n := by
  have h := Nat.size_pos.mpr hn
  have h1 : 2^(n.size-1) ≤ n := Nat.lt_size.mp (by omega)
  conv_lhs => arg 2; rw [← Nat.sub_add_cancel h]
  rw [pow_succ,mul_comm]
  exact Nat.mul_le_mul_left _ h1

lemma square_bound (j : ℕ) : (j:ℝ)^2 ≤ series 2 * 2^j := by
  have h := sum_series 2 {j}
  rwa [sum_singleton,div_pow,one_pow,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at h

lemma early_bound (a : Input) :
    (4:ℝ)^start a * ((a.L.size:ℝ)+5)^2 ≤ (49*series 2*2^28) * a.L := by
  let j := a.L.size/2
  have hl := a.length_bound
  have hs : 4 ≤ a.L.size := Nat.lt_size.mpr (by norm_num; omega)
  have h : (a.L.size:ℝ)+5 ≤ 7*(j:ℝ) := by
    exact_mod_cast (show a.L.size+5 ≤ 7*j by unfold j; omega)
  have exp : (4:ℝ)^start a * 2^j ≤ 2^28 * a.L := by
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_add]
    calc
      _ ≤ (2:ℝ)^(27+a.L.size) := pow_le_pow_right₀ (by norm_num)
        (by unfold start j; omega)
      _ ≤ _ := by
        rw [pow_add]
        have : (2:ℝ)^a.L.size ≤ 2*a.L := by
          exact_mod_cast size_power (show 0 < a.L by omega)
        linarith
  have h' : ((a.L.size:ℝ)+5)^2 ≤ 49*(series 2*2^j) :=
    (pow_le_pow_left₀ (by positivity) h 2).trans (by
      rw [mul_pow,show (7:ℝ)^2 = 49 by norm_num]
      exact mul_le_mul_of_nonneg_left (square_bound j) (by norm_num))
  have := series_pos 2
  refine (mul_le_mul_of_nonneg_left h' (by positivity)).trans ?_
  linarith [mul_le_mul_of_nonneg_left exp (series_pos 2)]

lemma quadtree (f : Branch) (m : ℕ) :
    (∑ i ∈ range m, (cells f i).card) ≤ 4^m := by
  have step (k : ℕ) : (cells f k).card ≤ 4^k := by
    induction k with
    | zero => simp [cells]
    | succ k ih =>
      rw [pow_succ']
      exact (children_count f k).trans (Nat.mul_le_mul_left _ ((card_filter_le ..).trans ih))
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,pow_succ]; have := step m; omega

def early (a : Input) (g : ℕ) (b : Pass (a.degree g)) :=
  ∑ i ∈ range (start a), ((cells b.f i).card:ℝ) * (a.degree g * (h a g i:ℝ)^2)

def jumpsWork (a : Input) (g m : ℕ) (b : Pass (a.degree g)) :=
  ∑ i ∈ jumps a g m, ((cells b.f i).card:ℝ) * charge a g i

def earlyConstant := 49*series 2*2^28
def jumpConstant := 2^25*(120000+35000*zeta2)

lemma early_le (hv : a.Valid g) (b : Pass (a.degree g)) :
    early a g b ≤ earlyConstant * (a.degree g * (a.L:ℝ)) := by
  have h : ∑ i ∈ range (start a), ((cells b.f i).card:ℝ) ≤ 4^start a :=
    by exact_mod_cast quadtree b.f (start a)
  calc
    _ ≤ (∑ i ∈ range (start a), ((cells b.f i).card:ℝ)) *
          (a.degree g * ((a.L.size:ℝ)+5)^2) := by
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      gcongr
      exact_mod_cast h_small hv i
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
      unfold earlyConstant
      linarith [mul_le_mul_of_nonneg_left (early_bound a) (Nat.cast_nonneg (α:=ℝ) (a.degree g))]

lemma jumps_le (hv : a.Valid g) (hm : m ≤ a.m g+7) (b : Pass (a.degree g)) :
    jumpsWork a g m b ≤ jumpConstant * (a.degree g * (a.L:ℝ)) := by
  refine le_trans (b:=(2:ℝ)^25 * a.degree g * ∑ i ∈ jumps a g m, charge a g i) ?_ ?_
  · rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (by exact_mod_cast count_level b (a.degree_bound g).1 i) (by unfold charge; positivity)
  · refine (mul_le_mul_of_nonneg_left (jump_cost hv hm) (by positivity)).trans_eq ?_
    unfold jumpConstant; ring

def chart (a : Input) (g m : ℕ) (b : Pass (a.degree g)) :=
  early a g b + jumpsWork a g m b + probes a g m b

def chartConstant := earlyConstant + jumpConstant + probeConstant

lemma chart_nonneg : 0 ≤ chartConstant := by
  have := series_pos 2
  have := probe_nonneg
  have hz : 0 ≤ zeta2 := tsum_nonneg (fun _ => by positivity)
  unfold chartConstant earlyConstant jumpConstant; positivity

theorem chart_le (hv : a.Valid g) (hm : m ≤ a.m g+7) (b : Pass (a.degree g)) :
    chart a g m b ≤ chartConstant * (a.degree g * (a.L:ℝ)) := by
  rw [chart,chartConstant,add_mul,add_mul]
  exact add_le_add (add_le_add (early_le hv b) (jumps_le hv hm b)) (probes_le hv hm b)

end CertifiedRoots.AllRoots.Work
