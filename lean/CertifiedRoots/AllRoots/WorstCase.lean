import CertifiedRoots.AllRoots.Capped

/-! Maximum over *all* nonzero finite binary64 inputs of the original
degree, including those with vanishing constant term. We charge the
input scan and origin output, the capped policy on the active row
and, exactly on refusal, the measured recovery schedule. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Capped
open Polynomial Filter Asymptotics
open Resource

def Resource.power : Resource → ℕ
  | words => 1
  | indexed => 2
  | live => 0

variable {ε : ℝ} (he : 0 < ε) (hu : ε < 1) {n : ℕ}

def recovery (r : Resource) (x : Row n) : ℝ :=
  match r with
  | words => measured_words x.property.1 x.property.2.1 he hu
  | indexed => measured_indexed x.property.1 x.property.2.1 he hu 1
  | live => live_words x.property.1 x.property.2.1 he hu

private def factor (b : ℕ) (r : Resource) : ℝ :=
  match r with
  | words => 75000 * Work.wordConstant * Work.fixed b 2100
  | indexed => 75000 * Work.wordConstant * (Work.fixed b 2100)^2
  | live => 4000000000000000 + 3720*(Work.fixed b 2100)^2*Work.series 2

private lemma factor_nn (b : ℕ) (r : Resource) : 0 ≤ factor b r := by
  have hw : 0 ≤ Work.wordConstant := by
    have := Work.chart_nonneg
    unfold Work.wordConstant Work.sweepConstant
    positivity
  have := Work.series_pos 2
  cases r <;> simp only [factor,Work.fixed] <;> positivity

private lemma degree_le (x : Row n) : (active x.val).natDegree ≤ n := by
  have nz : active x.val ≠ 0 := by
    intro h
    exact active_zero x.property.1 (by simp [h])
  have e := natDegree_X_pow_mul x.val.natTrailingDegree nz
  rw [active_eq,x.property.2.2] at e
  omega

private lemma recovery_bound (r : Resource) (x : Row n) :
    0 ≤ recovery he hu r x ∧
    recovery he hu r x ≤ factor (bits he) r * (n*(n.size:ℝ)^r.power) := by
  have hf := factor_nn (bits he) r
  by_cases hn : 0 < (active x.val).natDegree
  case neg =>
    have zz : recovery he hu r x = 0 := by
      cases r <;> simp only [recovery,measured_words,measured_indexed,live_words,dite_eq_right hn]
    rw [zz]
    exact ⟨le_rfl,by positivity⟩
  let e := schedule x.property.1 x.property.2.1 he hu hn
  have spec := Classical.choose_spec (plan_exists (x.property.2.1.active x.property.1)
    (active_zero x.property.1) hn he hu)
  have en : e.1.n ≤ n := (show e.1.n = _ from spec.1).le.trans (degree_le x)
  have hs : e.1.span = e.1.L := spec.2.2.1
  have hF : Work.fixed e.1.b e.1.τ ≤ Work.fixed (bits he) 2100 := by
    have hb : e.1.b = bits he := spec.2.1
    have ht : e.1.τ ≤ 2100 := spec.2.2.2.1
    unfold Work.fixed
    rw [hb]
    gcongr
  have hL : (e.1.L:ℝ) ≤ Work.fixed (bits he) 2100 * n.size := by
    apply (Work.log_factor e.1).trans
    have fx : 0 ≤ Work.fixed (bits he) 2100 := by unfold Work.fixed; positivity
    exact mul_le_mul hF (by exact_mod_cast Nat.size_le_size en) (by positivity) fx
  have low : 0 ≤ e.2.measured.words :=
    le_trans (by positivity) e.2.measured.bounds.1
  have hw : 0 ≤ Work.wordConstant := by
    have := Work.chart_nonneg
    unfold Work.wordConstant Work.sweepConstant
    positivity
  have m := measured_resources x.property.1 x.property.2.1 he hu hn
  cases r with
  | words =>
    have nn : 0 ≤ measured_words x.property.1 x.property.2.1 he hu := by
      simpa only [measured_words,dite_eq_left hn] using low
    refine ⟨nn,m.2.1.trans ?_⟩
    change 75000 * Work.wordConstant * (e.1.n*(e.1.L:ℝ)) ≤ _
    calc
      _ ≤ 75000 * Work.wordConstant * (n*(Work.fixed (bits he) 2100*n.size)) := by gcongr
      _ = _ := by simp only [factor,power]; ring
  | indexed =>
    have nn : 0 ≤ measured_indexed x.property.1 x.property.2.1 he hu 1 := by
      simp only [measured_indexed,dite_eq_left hn]
      exact mul_nonneg low (by positivity)
    refine ⟨nn,(m.2.2.2.1 1 le_rfl).trans ?_⟩
    change 75000 * Work.wordConstant * (e.1.n*(e.1.L:ℝ)^2*1) ≤ _
    calc
      _ ≤ 75000 * Work.wordConstant * (n*(Work.fixed (bits he) 2100*n.size)^2*1) := by gcongr
      _ = _ := by simp only [factor,power]; ring
  | live =>
    simp only [recovery,live_words,dite_eq_left hn,power,pow_zero,mul_one,factor]
    refine ⟨by positivity,(Work.live_fixed e.2.valid hs).trans ?_⟩
    have := Work.series_pos 2
    have fx : 0 ≤ Work.fixed e.1.b e.1.τ := by unfold Work.fixed; positivity
    gcongr

/-- Pointwise version of the measured word bound, for calls on a
smaller polynomial inside another construction. -/
theorem measured_word_bound {P : ℂ[X]} (hp : P ≠ 0) (row : BinaryRow P) :
    measured_words hp row he hu ≤ 75000 * Work.wordConstant * Work.fixed (bits he) 2100 *
      (P.natDegree * (P.natDegree.size : ℝ)) := by
  let x : Row P.natDegree := ⟨P,hp,row,rfl⟩
  simpa only [recovery, factor, power, pow_one, x] using
    (recovery_bound he hu words x).2

variable (D : ℕ) (policy : Policy ε)

/-- One scan, dispatch and space for the original input and output.
For indexed bits we also charge the width of an input address. -/
def outside (r : Resource) (n : ℕ) : ℝ :=
  2*((n:ℝ)+1) * (match r with | indexed => (n.size:ℝ)+1 | _ => 1)

open scoped Classical

/-- Fast scratch and recovery storage are charged additively, a safe
allowance even when those buffers are kept across a refusal. -/
def total (r : Resource) (x : Row n) : ℝ :=
  let early := dispatch D policy (active x.val)
  outside r n + early.charge r +
    if early.attempts.findSome? id = none then recovery he hu r x else 0

/-- A maximum is attained at every degree, not just a supremum. -/
theorem attained (r : Resource) (n : ℕ) :
    ∃ y : Row n, ∀ x : Row n, total he hu D policy r x ≤ total he hu D policy r y := by
  let : Nonempty (Row n) := ⟨binomial n⟩
  exact Finite.exists_max (total he hu D policy r)

def worst (r : Resource) (n : ℕ) :=
  total he hu D policy r (Classical.choose (attained he hu D policy r n))

theorem le_worst (r : Resource) (x : Row n) :
    total he hu D policy r x ≤ worst he hu D policy r n :=
  Classical.choose_spec (attained he hu D policy r n) x

private lemma outside_bound (r : Resource) (hn : 0 < n) :
    0 ≤ outside r n ∧ outside r n ≤ 8 * (n*(n.size:ℝ)^r.power) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs : (1:ℝ) ≤ n.size := by exact_mod_cast Nat.size_pos.mpr hn
  have ha : 2*((n:ℝ)+1) ≤ 4*n := by linarith
  have hb : (n.size:ℝ)+1 ≤ 2*(n.size:ℝ)^2 := by nlinarith
  constructor
  · cases r <;> simp only [outside] <;> positivity
  cases r with
  | words =>
    simp only [outside,power,mul_one,pow_one]
    nlinarith
  | live =>
    simp only [outside,power,mul_one,pow_zero]
    linarith
  | indexed =>
    simp only [outside,power]
    exact (mul_le_mul ha hb (by positivity) (by positivity)).trans_eq (by ring)

private lemma total_bound (r : Resource) (B : ℕ) (hn : 0 < n)
    (x : Row n) (hb : (dispatch D policy (active x.val)).charge r ≤ B) :
    0 ≤ total he hu D policy r x ∧ total he hu D policy r x ≤
      (8+B+factor (bits he) r) * (n*(n.size:ℝ)^r.power) := by
  let s := (n:ℝ)*(n.size:ℝ)^r.power
  have hs : 1 ≤ s := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn)
    (one_le_pow₀ (by exact_mod_cast Nat.size_pos.mpr hn))
  have hc : ((dispatch D policy (active x.val)).charge r:ℝ) ≤ B*s :=
    (show ((dispatch D policy (active x.val)).charge r:ℝ) ≤ B by exact_mod_cast hb).trans
      (le_mul_of_one_le_right (by positivity) hs)
  have ho := outside_bound r hn
  have hr := recovery_bound he hu r x
  have hf : 0 ≤ factor (bits he) r * s := mul_nonneg (factor_nn _ _) (by positivity)
  unfold total
  dsimp only
  rw [add_mul,add_mul]
  constructor
  · exact add_nonneg (add_nonneg ho.1 (by positivity)) (by split; exact hr.1; exact le_rfl)
  · exact add_le_add (add_le_add ho.2 hc) (by split; exact hr.2; exact hf)

/-- Uniform in the number of exact origin factors. No family of
maximizing inputs or bound on the early work is a hypothesis. -/
theorem upper (r : Resource) :
    worst he hu D policy r =O[atTop]
      (fun n : ℕ => (n:ℝ)*Real.log ((n:ℝ)+1)^r.power) := by
  obtain ⟨B,hB⟩ := uniform D policy r
  let K := 8+(B:ℝ)+factor (bits he) r
  apply IsBigO.of_bound (K*4^r.power)
  filter_upwards [eventually_ge_atTop 1] with n hn
  let y := Classical.choose (attained he hu D policy r n)
  have hy := total_bound he hu D policy r B hn y
    (hB _ (y.property.2.1.active y.property.1))
  have hlog : 0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (by simp)
  have hk : 0 ≤ K := by have := factor_nn (bits he) r; unfold K; positivity
  change ‖total he hu D policy r y‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg hy.1,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hlog _))]
  refine hy.2.trans ?_
  calc
    _ ≤ K * (n*(4*Real.log ((n:ℝ)+1))^r.power) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (Work.log_size hn).2 _) (by positivity)) hk
    _ = _ := by rw [mul_pow]; ring

/-- Above the cutoff, this input forces all four recovery sweeps. -/
theorem lower (hn : D < n) (large : 58*(bits he+2116) ≤ n) :
    (n:ℝ)*Real.log ((n:ℝ)+1) ≤ 10 * worst he hu D policy words n := by
  let x := binomial n
  have eq : (active x.val).natDegree = n := binomial_degree n
  have hh : 0 < (active x.val).natDegree := by omega
  let e := schedule x.property.1 x.property.2.1 he hu hh
  have spec := Classical.choose_spec (plan_exists (x.property.2.1.active x.property.1)
    (active_zero x.property.1) hh he hu)
  have en : e.1.n = n := spec.1.trans eq
  have eb : e.1.b = bits he := spec.2.1
  have big := Work.enough_degree e.1 spec.2.2.2.1 (by rwa [eb,en])
  have ls : Real.log ((n:ℝ)+1) ≤ e.1.L := by
    refine (Work.log_size (by omega : 0 < n)).1.trans ?_
    exact_mod_cast (show n.size ≤ e.1.L by unfold DyadicRecovery.Plan.Input.L; rw [en]; omega)
  -- The lower bound already holds for the radial work, even if
  -- all other parts of the sweeps were free.
  have h : (e.1.n:ℝ)*e.1.L ≤ 10*measured_words x.property.1 x.property.2.1 he hu :=
    (measured_resources x.property.1 x.property.2.1 he hu hh).2.2.1 big
  rw [en] at h
  apply le_trans ((mul_le_mul_of_nonneg_left ls (Nat.cast_nonneg n)).trans h)
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have dis : dispatch D policy (active x.val) = ⟨[],fun _ => 0⟩ :=
    ite_eq_right (by omega)
  apply le_trans _ (le_worst he hu D policy words x)
  simp only [total,dis,List.findSome?_nil,ite_true,Nat.cast_zero,add_zero]
  refine le_add_of_nonneg_of_le (outside_bound words (by omega : 0 < n)).1 ?_
  exact le_rfl

/-- Cost model for Corollary 4.2. Take the worst case over inputs of
the original degree for a fixed tolerance, degree cutoff and terminating
policy. The indexed bit charge uses the fast multiplication allowance `G = 1`. -/
theorem complete_resources :
    worst he hu D policy words =Θ[atTop] (fun n : ℕ => (n:ℝ)*Real.log ((n:ℝ)+1)) ∧
    worst he hu D policy indexed =O[atTop] (fun n : ℕ => (n:ℝ)*Real.log ((n:ℝ)+1)^2) ∧
    worst he hu D policy live =O[atTop] (fun n : ℕ => (n:ℝ)) := by
  refine ⟨⟨?_,?_⟩,upper he hu D policy indexed,?_⟩
  · simpa only [power,pow_one] using upper he hu D policy words
  · apply IsBigO.of_bound 10
    filter_upwards [eventually_gt_atTop D,eventually_ge_atTop (58*(bits he+2116))] with n hn large
    have h := lower he hu D policy hn large
    have nn : 0 ≤ (n:ℝ)*Real.log ((n:ℝ)+1) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by simp))
    rw [Real.norm_eq_abs,abs_of_nonneg nn,Real.norm_eq_abs]
    exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  · simpa only [power,pow_zero,mul_one] using upper he hu D policy live

end CertifiedRoots.AllRoots.Capped
