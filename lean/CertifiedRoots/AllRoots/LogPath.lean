import CertifiedRoots.AllRoots.Disks
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Logarithmic displacements. Maximizing the discounted upper bound
over time and finite subsets gives the integral Gronwall estimate
without differentiating any order statistics. -/
noncomputable section
namespace CertifiedRoots.AllRoots
open Polynomial Finset FastStage2 DyadicRecovery.Rows
variable {n : ℕ} {p q : ℂ[X]} {g : ℝ}

theorem Motion.exponential (m : Motion n p q g 0) (hg : 0 ≤ g) :
    Stable n p q (Real.exp g-1) := by
  classical
  apply of_subsets
  intro R hr s hs
  let sets := (range (n+1)).powersetCard s.card
  have mem (b) : b ∈ sets ↔ b ⊆ range (n+1) ∧ b.card = s.card := mem_powersetCard
  have hs' : s ∈ sets := (mem s).mpr ⟨hs,rfl⟩
  obtain ⟨a,ha,hp⟩ := exists_max_image sets (fun b => ∑ i ∈ b, wt R p i) ⟨s,hs'⟩
  let P := ∑ i ∈ a, wt R p i
  let cost := fun (b : Finset ℕ) (y : ℝ) => ∑ i ∈ b, wt R (m.a y-p) i
  let discount := fun b t => (P+cost b t)/Real.exp (g*t)
  have ct (b) : Continuous (cost b) := by
    unfold cost
    apply continuous_finsetSum
    intro i _
    have c : Continuous (fun y => (m.a y).coeff i) := continuous_iff_continuousAt.mpr
      (fun y => (m.deriv i y).continuousAt)
    simp only [wt,coeff_sub]
    exact (c.sub continuous_const).norm.mul continuous_const
  have cd (b) : Continuous (discount b) :=
    (continuous_const.add (ct b)).div (by fun_prop) (fun _ => Real.exp_ne_zero _)
  have mx (b) := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (zero_le_one' ℝ))
    (cd b).continuousOn
  choose time ht hmax using mx
  obtain ⟨d,hd,hm⟩ := exists_max_image sets (fun b => discount b (time b)) ⟨s,hs'⟩
  let M := discount d (time d)
  have upper (b) (hb : b ∈ sets) (t) (ht' : t ∈ Set.Icc (0:ℝ) 1) :
      P + cost b t ≤ M*Real.exp (g*t) :=
    (div_le_iff₀ (Real.exp_pos _)).mp ((hmax b ht').trans (hm b hb))
  have bound (t) (ht' : t ∈ Set.Icc (0:ℝ) (time d)) :
      ∑ i ∈ d, wt R (m.v t) i ≤ M*(Real.exp (g*t)*g) := by
    have ht1 : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht'.1,ht'.2.trans (ht d).2⟩
    obtain ⟨b,hb,eq,le⟩ := m.speed R hr t ht1 d ((mem d).mp hd).1
    have hb' := (mem b).mpr ⟨hb,eq.trans ((mem d).mp hd).2⟩
    rw [sub_zero,one_mul] at le
    rw [← mul_assoc,mul_comm _ g]
    refine le.trans (mul_le_mul_of_nonneg_left (le_trans ?_ (upper b hb' t ht1)) hg)
    refine le_trans ?_ (add_le_add (hp b hb') le_rfl)
    unfold cost
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    simp only [wt,coeff_sub,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr.le _)
    simpa [add_comm] using norm_add_le (p.coeff i) ((m.a t).coeff i - p.coeff i)
  have c : Continuous (fun t => ∑ i ∈ d, wt R (m.v t) i) :=
    continuous_finsetSum _ fun i _ => (m.cont i).norm.mul continuous_const
  have ce : Continuous (fun t => M*(Real.exp (g*t)*g)) := by fun_prop
  have step : cost d (time d) ≤ M*Real.exp (g*time d)-M := by
    refine (m.moving hr d (ht d).1).trans ?_
    refine (intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) (ht d).1
      (c.intervalIntegrable ..) (ce.intervalIntegrable ..) bound).trans_eq ?_
    have der (t : ℝ) : HasDerivAt (fun x => M*Real.exp (g*x)) (M*(Real.exp (g*t)*g)) t :=
      by simpa using (((hasDerivAt_id' t).const_mul g).exp.const_mul M)
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=time d)
      (fun t _ => der t) (ce.intervalIntegrable ..)
  have eq : M*Real.exp (g*time d) = P+cost d (time d) := div_mul_cancel₀ _ (Real.exp_ne_zero _)
  have hM : M ≤ P := by linarith
  refine ⟨a,((mem a).mp ha).1,((mem a).mp ha).2,?_⟩
  have last := upper s hs' 1 (Set.right_mem_Icc.mpr zero_le_one)
  unfold cost at last
  rw [m.stop,mul_one] at last
  change _ ≤ (Real.exp g-1)*P
  linarith [mul_le_mul_of_nonneg_right hM (Real.exp_pos g).le]

def arc (r d : Fin n → ℂ) (t : ℝ) (i : Fin n) := r i * Complex.exp (t*d i)

def logarithmic (c : ℂ) (r d : Fin n → ℂ) (hg : 0 ≤ g)
    (he : (∑ i, ‖d i‖^2)*((n:ℝ)*(n+1)/2) ≤ g^2) :
    Motion n (prodPoly c r) (prodPoly c (fun i => r i * Complex.exp (d i))) g 0 where
  a t := prodPoly c (arc r d t)
  v t := ∑ i, C (-(arc r d t i*d i)) * lagrangeQ c (arc r d t) i
  start := by rw [show arc r d 0 = r by funext i; simp [arc]]
  stop := by rw [show arc r d 1 = fun i => r i * Complex.exp (d i) by funext i; simp [arc]]
  deriv j t := by
    apply deriv_factors
    intro i
    have h : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 t := by
      simpa using (hasDerivAt_id' t).ofReal_comp
    simpa [arc,mul_assoc] using ((h.mul_const (d i)).cexp.const_mul (r i))
  cont j := continuous_velocity c (arc r d) (fun t i => arc r d t i*d i)
    (fun i => by unfold arc; fun_prop) (fun i => by unfold arc; fun_prop) j
  speed := by
    intro R hr t _ s hs
    refine relative_speed _ _ (column c (arc r d t)) d d hr hg (by norm_num : (0:ℝ) < 1)
      s hs (by simp) he ?_ (sparse_test hr c _ s hs)
    intro j _
    rw [finsetSum_coeff]
    exact sum_congr rfl fun i _ => by simp only [column,coeff_C_mul]; ring

/-- Equation (3.1). The exponential path works for any specified
logarithmic displacements. The preprint chooses ones of least modulus. -/
theorem log_transfer (c : ℂ) (r d : Fin n → ℂ) :
    Stable n (prodPoly c r) (prodPoly c (fun i => r i * Complex.exp (d i)))
      (Real.exp (energy (fun i => ‖d i‖))-1) := by
  have hg : 0 ≤ energy (fun i => ‖d i‖) := Real.sqrt_nonneg _
  exact (logarithmic c r d hg (energy_sq _).ge).exponential hg

lemma log_disk {z : ℂ} {e : ℝ} (hz : ‖z‖ ≤ e) (he : e < 1) :
    ‖Complex.log (1+z)‖ ≤ -Real.log (1-e) := by
  have h := Complex.hasSum_taylorSeries_log (hz.trans_lt he)
  have he' := (norm_nonneg _).trans hz
  have h' := Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg he').trans_lt he)
  have shift := (hasSum_nat_add_iff 1 (f:=fun j : ℕ =>
    (-1:ℂ)^(j+1)*z^j/j) (g:=Complex.log (1+z))).mpr (by simpa using h)
  refine shift.norm_le_of_bounded h' fun i => ?_
  simp only [norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    Complex.norm_natCast]
  push_cast
  gcongr

theorem log_disk_transfer (c : ℂ) (r z : Fin n → ℂ) (e : Fin n → ℝ)
    (nn : ∀ i, 0 ≤ e i) (small : ∀ i, e i < 1)
    (matchDisk : ∀ i, ‖z i - r i‖ ≤ e i * ‖r i‖) :
    Stable n (prodPoly c r) (prodPoly c z)
      (Real.exp (energy (fun i => -Real.log (1-e i)))-1) := by
  obtain ⟨d,rfl,bound⟩ := relative_motion nn matchDisk
  let v := fun i => Complex.log (1+d i)
  have hv (i) : Complex.exp (v i) = 1+d i := by
    apply Complex.exp_log
    intro eq
    have h := (bound i).trans_lt (small i)
    rw [eq_neg_of_add_eq_zero_right eq,norm_neg,norm_one] at h
    exact (lt_irrefl _) h
  have step := log_transfer c r v
  simp_rw [hv] at step
  refine step.relax (sub_le_sub ?_ le_rfl)
  apply Real.exp_le_exp.mpr
  unfold energy
  apply Real.sqrt_le_sqrt
  exact mul_le_mul_of_nonneg_right (sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (log_disk (bound i) (small i)) _) (by positivity)

end CertifiedRoots.AllRoots
