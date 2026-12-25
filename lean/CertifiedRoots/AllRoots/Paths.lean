import CertifiedRoots.AllRoots.Certificates


/-! Disk transfer after the instantaneous sparse-test inequality.
The maximizing time, coefficient set and input set can all differ.
No differentiability of the sorted magnitudes is used. -/
noncomputable section
namespace CertifiedRoots.AllRoots
open Finset Polynomial DyadicRecovery.Rows

structure Motion (n : ℕ) (p q : ℂ[X]) (g u : ℝ) where
  a : ℝ → ℂ[X]
  v : ℝ → ℂ[X]
  start : a 0 = p
  stop : a 1 = q
  deriv : ∀ i t, HasDerivAt (fun x => (a x).coeff i) ((v t).coeff i) t
  cont : ∀ i, Continuous (fun x => (v x).coeff i)
  speed : ∀ R : ℝ, 0 < R → ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s ⊆ range (n+1),
    ∃ b ⊆ range (n+1), b.card = s.card ∧
      (1-u) * ∑ i ∈ s, wt R (v t) i ≤ g * ∑ i ∈ b, wt R (a t) i

variable {n : ℕ} {p q : ℂ[X]} {g u R D : ℝ}

theorem Motion.moving (m : Motion n p q g u) (hr : 0 < R)
    (s : Finset ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ i ∈ s, wt R (m.a x-p) i ≤ ∫ t in (0:ℝ)..x, ∑ i ∈ s, wt R (m.v t) i := by
  have hc (i) : Continuous (fun t => wt R (m.v t) i) := (m.cont i).norm.mul continuous_const
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hc i).intervalIntegrable ..)]
  apply sum_le_sum
  intro i _
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=x)
    (f:=fun z => (m.a z).coeff i) (f':=fun z => (m.v z).coeff i)
    (fun z _ => m.deriv i z) ((m.cont i).intervalIntegrable ..)
  rw [m.start] at eq
  simp only [wt,coeff_sub,← eq,intervalIntegral.integral_mul_const]
  exact mul_le_mul_of_nonneg_right (intervalIntegral.norm_integral_le_integral_norm hx)
    (pow_nonneg hr.le _)

/-- Integrating the differential estimate proves the bound on the
full product. The allowance can be either the sharp rational value
or a larger certified upper bound. -/
theorem Motion.transfer (m : Motion n p q g u) (hg : 0 ≤ g) (hu : u < 1)
    {ε : ℝ} (gap : 0 < 1-u-g) (budget : g ≤ (1-u-g)*ε) : Stable n p q ε := by
  classical
  apply of_subsets
  intro R hr s hs
  let sets := (range (n+1)).powersetCard s.card
  have mem (b) : b ∈ sets ↔ b ⊆ range (n+1) ∧ b.card = s.card := mem_powersetCard
  have hs' : s ∈ sets := (mem s).mpr ⟨hs,rfl⟩
  let cost := fun (b : Finset ℕ) (y : ℝ) => ∑ i ∈ b, wt R (m.a y-p) i
  have ct (b) : Continuous (cost b) := by
    unfold cost
    apply continuous_finsetSum
    intro i _
    have c : Continuous (fun y => (m.a y).coeff i) := continuous_iff_continuousAt.mpr
      (fun y => (m.deriv i y).continuousAt)
    simp only [wt,coeff_sub]
    exact (c.sub continuous_const).norm.mul continuous_const
  have mx (b) := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (zero_le_one' ℝ))
    (ct b).continuousOn
  choose time ht hmax using mx
  obtain ⟨d,hd,hm⟩ := exists_max_image sets (fun b => cost b (time b)) ⟨s,hs'⟩
  obtain ⟨a,ha,hp⟩ := exists_max_image sets (fun b => ∑ i ∈ b, wt R p i) ⟨s,hs'⟩
  let M := cost d (time d)
  let P := ∑ i ∈ a, wt R p i
  have hP : 0 ≤ P := sum_nonneg (fun i _ => pos hr p i)
  have hM : 0 ≤ M := sum_nonneg (fun i _ => pos hr _ i)
  have upper (b) (hb : b ∈ sets) (t) (ht' : t ∈ Set.Icc (0:ℝ) 1) :
      cost b t ≤ M := (hmax b ht').trans (hm b hb)
  have bound (t) (ht' : t ∈ Set.Icc (0:ℝ) (time d)) :
      ∑ i ∈ d, wt R (m.v t) i ≤ g*(P+M)/(1-u) := by
    have ht1 : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht'.1,ht'.2.trans (ht d).2⟩
    obtain ⟨b,hb,eq,le⟩ := m.speed R hr t ht1 d ((mem d).mp hd).1
    have hb' := (mem b).mpr ⟨hb,eq.trans ((mem d).mp hd).2⟩
    rw [le_div_iff₀ (sub_pos.mpr hu),mul_comm]
    refine le.trans (mul_le_mul_of_nonneg_left (le_trans ?_ (add_le_add (hp b hb')
      (upper b hb' t ht1))) hg)
    unfold cost
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    simp only [wt,coeff_sub,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr.le _)
    simpa [add_comm] using norm_add_le (p.coeff i) ((m.a t).coeff i - p.coeff i)
  have c : Continuous (fun t => ∑ i ∈ d, wt R (m.v t) i) := by
    exact continuous_finsetSum _ fun i _ => (m.cont i).norm.mul continuous_const
  have step : M ≤ g*(P+M)/(1-u) := by
    refine (m.moving hr d (ht d).1).trans ?_
    refine (intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) (ht d).1
      (c.intervalIntegrable ..) (continuous_const.intervalIntegrable ..) bound).trans ?_
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (ht d).2
  refine ⟨a,((mem a).mp ha).1,((mem a).mp ha).2,?_⟩
  have last := upper s hs' 1 (Set.right_mem_Icc.mpr zero_le_one)
  unfold cost at last
  rw [m.stop] at last
  refine last.trans ?_
  change M ≤ ε*P
  apply le_of_mul_le_mul_left _ gap
  nlinarith [(le_div_iff₀ (sub_pos.mpr hu)).mp step,mul_le_mul_of_nonneg_right budget hP]

theorem Motion.disk (m : Motion n p q g u) (hg : 0 ≤ g) (hu : u ≤ g)
    (hd : 0 ≤ D) (small : D ≤ 1/64) (he : 8*g^2 ≤ D^2) :
    Stable n p q (3*D/8) := by
  have h1 : g ≤ (9/25) * D := by
    by_contra! bad
    nlinarith [mul_pos (sub_pos.mpr bad) (show 0 < g + (9/25)*D by linarith)]
  apply m.transfer hg (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left (show u+g ≤ (18/25)*D by linarith) hd]

end CertifiedRoots.AllRoots
