import CertifiedRoots.AllRoots.Accounting

/-! Uniform indexed bit and live-word bounds for the same plan and
four measured sweeps that generate the recovery output. The size
parameter is the degree after stripping the exact origins. -/
noncomputable section
namespace CertifiedRoots.AllRoots
open Filter Asymptotics Polynomial DyadicRecovery
variable {P : ℂ[X]} {ε : ℝ}

def live_words (hp : P ≠ 0) (row : BinaryRow P) (he : 0 < ε) (hu : ε < 1) : ℝ :=
  if hn : 0 < (active P).natDegree then
    let e := schedule hp row he hu hn
    Work.live e.1 e.2.g
  else 0

def measured_indexed (hp : P ≠ 0) (row : BinaryRow P) (he : 0 < ε) (hu : ε < 1)
    (G : ℝ) : ℝ :=
  if hn : 0 < (active P).natDegree then
    let e := schedule hp row he hu hn
    e.2.measured.words * (e.1.L*G)
  else 0

theorem measured_resources (hp : P ≠ 0) (row : BinaryRow P) (he : 0 < ε) (hu : ε < 1)
    (hn : 0 < (active P).natDegree) :
    let e := schedule hp row he hu hn
    let W := measured_words hp row he hu
    run hp row he hu [] = e.2.search.points ++ List.replicate P.natTrailingDegree 0 ∧
    W ≤ 75000*Work.wordConstant*(e.1.n*(e.1.L:ℝ)) ∧
    (29*e.1.L < e.1.n → e.1.n*(e.1.L:ℝ) ≤ 10*W) ∧
    (∀ G : ℝ, 1 ≤ G → measured_indexed hp row he hu G ≤
      75000*Work.wordConstant*(e.1.n*(e.1.L:ℝ)^2*G)) ∧
    live_words hp row he hu ≤ 4000000000000000*e.1.n + 1860*(e.1.L:ℝ)^2 := by
  let e := schedule hp row he hu hn
  have hs : e.1.span = e.1.L :=
    (Classical.choose_spec (plan_exists (row.active hp) (active_zero hp) hn he hu)).2.2.1
  have h := recovery_accounting hp row he hu hn
  simp only [measured_words,measured_indexed,live_words,dite_eq_left hn]
  have bound := e.2.measured.bounds.2
  refine ⟨h.1,bound.trans ?_,e.2.measured.radial_lower e.2.valid hs,?_,?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Work.words_le e.2.valid hs _) (by norm_num)
  · intro G hG
    have t := mul_le_mul_of_nonneg_right bound
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) e.1.L) (zero_le_one.trans hG))
    rw [mul_assoc] at t
    rw [mul_assoc]
    exact t.trans (mul_le_mul_of_nonneg_left (h.2.2.2 G hG) (by norm_num))
  · exact_mod_cast h.2.2.1

theorem live_linear (he : 0 < ε) (hu : ε < 1) (p : ℕ → ℂ[X])
    (hp : ∀ n, p n ≠ 0) (row : ∀ n, BinaryRow (p n))
    (degree : ∀ᶠ n in atTop, (active (p n)).natDegree = n) :
    (fun n => live_words (hp n) (row n) he hu) =O[atTop] (fun n : ℕ => (n:ℝ)) := by
  apply IsBigO.of_bound (4000000000000000+3720*(Work.fixed (bits he) 2100)^2*Work.series 2)
  filter_upwards [degree,eventually_ge_atTop 1] with n eq pos
  have hn : 0 < (active (p n)).natDegree := by omega
  let e := schedule (hp n) (row n) he hu hn
  have spec := Classical.choose_spec (plan_exists ((row n).active (hp n)) (active_zero (hp n)) hn he hu)
  have specn : e.1.n = n := spec.1.trans eq
  have hs : e.1.span = e.1.L := spec.2.2.1
  have lim : Work.fixed e.1.b e.1.τ ≤ Work.fixed (bits he) 2100 := by
    have hb : e.1.b = bits he := spec.2.1
    have ht : e.1.τ ≤ 2100 := spec.2.2.2.1
    unfold Work.fixed
    rw [hb]
    gcongr
  have live := Work.live_fixed e.2.valid hs
  rw [specn] at live
  simp only [live_words,dite_eq_left hn,Real.norm_eq_abs,Nat.abs_cast]
  refine live.trans ?_
  have := Work.series_pos 2
  have hh : 0 ≤ Work.fixed e.1.b e.1.τ := by unfold Work.fixed; positivity
  gcongr

theorem indexed_log_squared (he : 0 < ε) (hu : ε < 1) (p : ℕ → ℂ[X])
    (hp : ∀ n, p n ≠ 0) (row : ∀ n, BinaryRow (p n))
    (degree : ∀ᶠ n in atTop, (active (p n)).natDegree = n) :
    (fun n => measured_indexed (hp n) (row n) he hu 1) =O[atTop]
      (fun n : ℕ => (n:ℝ)*Real.log ((n:ℝ)+1)^2) := by
  have len {n : ℕ} (eq : (active (p n)).natDegree = n) (hn : 0 < (active (p n)).natDegree) :
      ((schedule (hp n) (row n) he hu hn).1.L:ℝ) ≤
        4*Work.fixed (bits he) 2100 * Real.log ((n:ℝ)+1) := by
    let e := schedule (hp n) (row n) he hu hn
    have spec := Classical.choose_spec (plan_exists ((row n).active (hp n)) (active_zero (hp n)) hn he hu)
    have hb : e.1.b = bits he := spec.2.1
    have ht : e.1.τ ≤ 2100 := spec.2.2.2.1
    have bound := Work.log_factor e.1
    rw [show e.1.n = n from spec.1.trans eq,hb] at bound
    refine bound.trans ?_
    rw [mul_comm (4:ℝ),mul_assoc]
    have lim : Work.fixed (bits he) e.1.τ ≤ Work.fixed (bits he) 2100 := by unfold Work.fixed; gcongr
    exact mul_le_mul lim (Work.log_size (eq ▸ hn)).2 (by positivity) (by unfold Work.fixed; positivity)
  obtain ⟨C,hC⟩ := (measured_theta he hu p hp row degree).1.bound
  apply IsBigO.of_bound (C*(4*Work.fixed (bits he) 2100))
  filter_upwards [degree,eventually_ge_atTop 1,hC] with n eq pos upper
  have hn : 0 < (active (p n)).natDegree := by omega
  have l := len eq hn
  have lg : 0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (by simp)
  simp only [measured_words,dite_eq_left hn] at upper
  simp only [measured_indexed,dite_eq_left hn,mul_one,norm_mul,Real.norm_eq_abs,
    Nat.abs_cast,abs_of_nonneg (sq_nonneg (Real.log ((n:ℝ)+1)))]
  simp only [norm_mul,Real.norm_eq_abs,Nat.abs_cast,abs_of_nonneg lg] at upper
  exact (mul_le_mul upper l (by positivity) ((abs_nonneg _).trans upper)).trans_eq (by ring)

end CertifiedRoots.AllRoots
