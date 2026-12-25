import CertifiedRoots.AllRoots.Complete
import CertifiedRoots.AllRoots.Asymptotic

/-! Relate the charges to the very execution whose output is returned.
A degree-zero active row only needs the exact origins. -/
noncomputable section
namespace CertifiedRoots.AllRoots
open Polynomial DyadicRecovery

variable {P : ℂ[X]} {ε : ℝ}

def schedule (hp : P ≠ 0) (row : BinaryRow P) (he : 0 < ε) (hu : ε < 1)
    (hn : 0 < (active P).natDegree) : Σ a : Plan.Input, Traversal.Execution a (active P) :=
  let plan := plan_exists (row.active hp) (active_zero hp) hn he hu
  let a := Classical.choose plan
  have spec := Classical.choose_spec plan
  have lead : (active P).coeff a.n ≠ 0 := by
    rw [show a.n = _ from spec.1,coeff_natDegree,leadingCoeff_ne_zero]
    intro h
    exact active_zero hp (by simp [h])
  ⟨a,Traversal.execute (active_zero hp) lead spec.2.2.2.2⟩

theorem recovery_accounting (hp : P ≠ 0) (row : BinaryRow P) (he : 0 < ε) (hu : ε < 1)
    (hn : 0 < (active P).natDegree) :
    let e := schedule hp row he hu hn
    run hp row he hu [] = e.2.search.points ++ List.replicate P.natTrailingDegree 0 ∧
    Work.Charged (bits he) (active P).natDegree (Work.words e.2.sweeps) ∧
    Work.live e.1 e.2.g ≤ 4000000000000000*e.1.n + 1860*e.1.L^2 ∧
    (∀ G : ℝ, 1 ≤ G → Work.indexed e.2.sweeps G ≤
      Work.wordConstant * (e.1.n*(e.1.L:ℝ)^2*G)) := by
  let plan := plan_exists (row.active hp) (active_zero hp) hn he hu
  let a := Classical.choose plan
  have spec := Classical.choose_spec plan
  let e := (schedule hp row he hu hn).2
  have hs : a.span = a.L := spec.2.2.1
  refine ⟨?_,⟨a,e.g,e.sweeps,spec.1,spec.2.1,spec.2.2.2.1,e.valid,hs,rfl⟩,
    Work.live_le e.valid hs,fun _ h => Work.indexed_le e.valid hs e.sweeps h⟩
  have empty {m n : ℕ} (eq : m = n) :
      (eq ▸ ([] : Attempts m (active P) ε) : Attempts n (active P) ε) = [] := by
    subst n; rfl
  unfold run
  rw [dite_eq_right hn.ne']
  dsimp only
  rw [empty]
  rfl

open Filter Asymptotics

/-- Charge for the recovery sweeps. Origin stripping and outputting
the exact zeros incur a separate linear charge in the input degree. -/
def recovery_words (hp : P ≠ 0) (row : BinaryRow P) (he : 0 < ε) (hu : ε < 1) : ℝ :=
  if hn : 0 < (active P).natDegree then Work.words (schedule hp row he hu hn).2.sweeps else 0

/-- The charge for the generated execution, uniformly in the choice of
input of each active degree. No separation or condition-number hypotheses. -/
theorem recovery_theta (he : 0 < ε) (hu : ε < 1) (p : ℕ → ℂ[X])
    (hp : ∀ n, p n ≠ 0) (row : ∀ n, BinaryRow (p n))
    (degree : ∀ᶠ n in atTop, (active (p n)).natDegree = n) :
    (fun n => recovery_words (hp n) (row n) he hu) =Θ[atTop]
      (fun n : ℕ => (n:ℝ)*Real.log ((n:ℝ)+1)) := by
  apply Work.theta (b:=bits he)
  filter_upwards [degree,eventually_ge_atTop 1] with n eq pos
  have hn : 0 < (active (p n)).natDegree := by omega
  have h := (recovery_accounting (hp n) (row n) he hu hn).2.1
  rw [eq] at h
  simpa only [recovery_words,dite_eq_left hn] using h

/-- The charge with the stored degree of each actual long-block probe
in place of its potential majorant, in the same four sweeps. -/
def measured_words (hp : P ≠ 0) (row : BinaryRow P) (he : 0 < ε) (hu : ε < 1) : ℝ :=
  if hn : 0 < (active P).natDegree then (schedule hp row he hu hn).2.measured.words else 0

lemma measured_bounds (hp : P ≠ 0) (row : BinaryRow P) (he : 0 < ε) (hu : ε < 1)
    (hn : 0 < (active P).natDegree) :
    let n := (active P).natDegree
    (n:ℝ)*Real.log ((n:ℝ)+1) ≤ measured_words hp row he hu ∧
    measured_words hp row he hu ≤ 75000*recovery_words hp row he hu := by
  let plan := plan_exists (row.active hp) (active_zero hp) hn he hu
  let e := schedule hp row he hu hn
  have eq : e.1.n = (active P).natDegree := (Classical.choose_spec plan).1
  have h := e.2.measured.bounds
  have low := h.1
  rw [eq] at low
  simp only [measured_words,recovery_words,dite_eq_left hn]
  exact ⟨(mul_le_mul_of_nonneg_left (Work.log_size hn).1 (Nat.cast_nonneg _)).trans low,h.2⟩

theorem measured_theta (he : 0 < ε) (hu : ε < 1) (p : ℕ → ℂ[X])
    (hp : ∀ n, p n ≠ 0) (row : ∀ n, BinaryRow (p n))
    (degree : ∀ᶠ n in atTop, (active (p n)).natDegree = n) :
    (fun n => measured_words (hp n) (row n) he hu) =Θ[atTop]
      (fun n : ℕ => (n:ℝ)*Real.log ((n:ℝ)+1)) := by
  have lim := degree.and (eventually_ge_atTop 1)
  have bounds : ∀ᶠ n : ℕ in atTop,
      ‖(n:ℝ)*Real.log ((n:ℝ)+1)‖ ≤ ‖measured_words (hp n) (row n) he hu‖ ∧
      ‖measured_words (hp n) (row n) he hu‖ ≤ 75000*‖recovery_words (hp n) (row n) he hu‖ := by
    filter_upwards [lim] with n h
    have m := measured_bounds (hp n) (row n) he hu (by omega)
    dsimp only at m
    rw [h.1] at m
    have nonneg : 0 ≤ (n:ℝ)*Real.log ((n:ℝ)+1) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by simp))
    simp only [Real.norm_eq_abs,abs_of_nonneg nonneg,abs_of_nonneg (nonneg.trans m.1)]
    exact ⟨m.1,m.2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))⟩
  refine ⟨?_,IsBigO.of_bound 1 (bounds.mono fun n h => by simpa using h.1)⟩
  exact (IsBigO.of_bound 75000 (bounds.mono fun n h => h.2)).trans
    (recovery_theta he hu p hp row degree).1

end CertifiedRoots.AllRoots
