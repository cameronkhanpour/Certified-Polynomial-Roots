import CertifiedRoots.AllRoots.Generation

/-! Public all-roots guarantee for the mathematical solver. The caller
supplies finite coefficients and the requested tolerance. No plan,
precision, disk paths, separation or fallback evidence are inputs. -/
noncomputable section
namespace CertifiedRoots.AllRoots
open Polynomial DyadicRecovery DyadicRecovery.Endpoint

/-- A finite binary64 component is an integer significand times
2^(k-1074). Subnormals use k = 0, normals use 0 ≤ k ≤ 2045. -/
def Component (e f : ℕ) (x : ℝ) :=
  ∃ (m : ℤ) (k : ℕ), |m| < 2^53 ∧ k + 53 ≤ e + f ∧ x = m * (2:ℝ)^k / 2^e

def Format (e f : ℕ) (P : ℂ[X]) :=
  ∀ j ≤ P.natDegree, Component e f (P.coeff j).re ∧ Component e f (P.coeff j).im

abbrev BinaryRow := Format 1074 1024

theorem Component.scale {e f : ℕ} {x : ℝ} (h : Component e f x) :
    (∃ b : ℕ, (2:ℝ)^e * |x| = b) ∧ |x| < 2^f := by
  obtain ⟨m,k,hm,hk,rfl⟩ := h
  rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^k),
    abs_of_pos (by positivity : 0 < (2:ℝ)^e)]
  constructor
  · refine ⟨m.natAbs * 2^k,?_⟩
    rw [mul_div_cancel₀ _ (by positivity)]
    have hx : (m.natAbs:ℝ) = |(m:ℝ)| := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    rw [Nat.cast_mul,hx,Nat.cast_pow,Nat.cast_ofNat]
  · rw [div_lt_iff₀ (by positivity),← pow_add]
    refine (mul_lt_mul_of_pos_right (show |(m:ℝ)| < 2^53 by exact_mod_cast hm)
      (by positivity : 0 < (2:ℝ)^k)).trans_le ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Exact origin stripping, also for a monomial. -/
def active (P : ℂ[X]) := P /ₘ (X^P.natTrailingDegree)

lemma active_eq (P : ℂ[X]) : X^P.natTrailingDegree * active P = P := by
  have h : X^P.natTrailingDegree ∣ P := X_pow_dvd_iff.mpr fun _ hi =>
    by_contra fun h => (not_le.mpr hi) (natTrailingDegree_le_of_ne_zero h)
  simpa only [active,(modByMonic_eq_zero_iff_dvd (monic_X_pow _)).mpr h,zero_add]
    using modByMonic_add_div P (X^P.natTrailingDegree)

lemma active_zero {P : ℂ[X]} (hp : P ≠ 0) : (active P).coeff 0 ≠ 0 := by
  rw [← coeff_X_pow_mul (active P) P.natTrailingDegree 0,active_eq,zero_add]
  exact coeff_natTrailingDegree_ne_zero.mpr hp

lemma BinaryRow.active {P : ℂ[X]} (hp : P ≠ 0) (h : BinaryRow P) :
    BinaryRow (AllRoots.active P) := by
  have nz : AllRoots.active P ≠ 0 := by intro e; exact active_zero hp (by simp [e])
  have deg := natDegree_X_pow_mul P.natTrailingDegree nz
  rw [active_eq] at deg
  intro j hj
  rw [← coeff_X_pow_mul _ P.natTrailingDegree,active_eq]
  exact h _ (by omega)

private lemma budget_exists {ε : ℝ} (he : 0 < ε) : ∃ b : ℕ, 1/(2:ℝ)^b ≤ ε := by
  obtain ⟨b,h⟩ := exists_pow_lt_of_lt_one he (by norm_num : (1:ℝ)/2 < 1)
  exact ⟨b,by simpa [div_pow] using h.le⟩

/-- The smallest b with 2^(-b) ≤ ε. -/
def bits {ε : ℝ} (he : 0 < ε) := Nat.find (budget_exists he)

theorem bits_spec {ε : ℝ} (he : 0 < ε) (hu : ε < 1) :
    1 ≤ bits he ∧ 1/(2:ℝ)^bits he ≤ ε ∧ ∀ k < bits he, ε < 1/(2:ℝ)^k := by
  have b : 1/(2:ℝ)^bits he ≤ ε := Nat.find_spec (budget_exists he)
  refine ⟨?_,b,fun k hk => lt_of_not_ge (Nat.find_min (budget_exists he) hk)⟩
  by_contra h
  rw [show bits he = 0 by omega,pow_zero,div_one] at b
  exact hu.not_ge b

private theorem format_plan {e f : ℕ} {p : ℂ[X]} (row : Format e f p) (h0 : p.coeff 0 ≠ 0)
    (hn : 0 < p.natDegree) {ε : ℝ} (he : 0 < ε) (hu : ε < 1) :
    ∃ a : Plan.Input, a.n = p.natDegree ∧ a.b = bits he ∧ a.span = a.L ∧
      a.τ ≤ e+f+2 ∧ Spread a p := by
  have nz : p ≠ 0 := by intro e; simp [e] at h0
  have hi (j) (hj : j ≤ p.natDegree) :
      (∃ b : ℕ, (2:ℝ)^e * peak (p.coeff j) = b) ∧ peak (p.coeff j) < 2^f := by
    obtain ⟨hx,hy⟩ := row j hj
    obtain ⟨⟨x,hx⟩,ux⟩ := hx.scale
    obtain ⟨⟨y,hy⟩,uy⟩ := hy.scale
    refine ⟨⟨max x y,?_⟩,max_lt ux uy⟩
    rw [peak,mul_max_of_nonneg _ _ (by positivity),hx,hy,Nat.cast_max]
  choose! b hb using fun j hj => (hi j hj).1
  let t := measuredSpread p.natDegree b
  have ht : 3 ≤ t := by unfold t measuredSpread; omega
  let a : Plan.Input := ⟨p.natDegree,bits he,t,bits he+t+p.natDegree.size+16,
    hn,(bits_spec he hu).1,ht,by constructor <;> omega⟩
  have lead : p.coeff a.n ≠ 0 := leadingCoeff_ne_zero.mpr nz
  obtain ⟨size,spread⟩ := measured (a:=a) h0 lead b rfl ((2:ℝ)^e) (by positivity)
    hb e f le_rfl (fun j hj => (hi j hj).2)
  exact ⟨a,rfl,rfl,rfl,size,spread⟩

theorem plan_exists {p : ℂ[X]} (row : BinaryRow p) (h0 : p.coeff 0 ≠ 0)
    (hn : 0 < p.natDegree) {ε : ℝ} (he : 0 < ε) (hu : ε < 1) :
    ∃ a : Plan.Input, a.n = p.natDegree ∧ a.b = bits he ∧ a.span = a.L ∧
      a.τ ≤ 2100 ∧ Spread a p :=
  format_plan row h0 hn he hu

/-- Algorithm 1. A successful optional attempt carries evidence for a
sufficient test. A refusal is `none`. If all attempts decline, the
solver uses the recovery construction of Section 4. -/
def run {P : ℂ[X]} (hp : P ≠ 0) (row : BinaryRow P) {ε : ℝ} (he : 0 < ε)
    (hu : ε < 1) (xs : Attempts (active P).natDegree (active P) ε) : List ℂ :=
  if hn : (active P).natDegree = 0 then List.replicate P.natTrailingDegree 0
  else
    let plan := plan_exists (row.active hp) (active_zero hp) (Nat.pos_of_ne_zero hn) he hu
    let a := Classical.choose plan
    have spec := Classical.choose_spec plan
    have lead : (active P).coeff a.n ≠ 0 := by
      rw [show a.n = _ from spec.1,coeff_natDegree,leadingCoeff_ne_zero]
      intro h
      exact active_zero hp (by simp [h])
    solve a (spec.1.symm ▸ xs) (fun _ => Traversal.generate (active_zero hp) lead spec.2.2.2.2) P.natTrailingDegree

/-- Correctness in Corollary 4.2. The attempts supply their own
certificates. The returned multiset belongs to the reconstructed
polynomial `Q`, so repeated input roots may split. -/
theorem run_correct {P : ℂ[X]} (hp : P ≠ 0) (row : BinaryRow P) {ε : ℝ}
    (he : 0 < ε) (hu : ε < 1) (xs : Attempts (active P).natDegree (active P) ε) :
    let z := run hp row he hu xs
    let Q := product P.leadingCoeff z
    (∀ w ∈ z, Dyadic w) ∧ Correct P.natDegree P ε z ∧
      Q.natDegree = P.natDegree ∧ Q.roots = (z : Multiset ℂ) := by
  have nz : active P ≠ 0 := by intro e; exact active_zero hp (by simp [e])
  have deg := natDegree_X_pow_mul P.natTrailingDegree nz
  rw [active_eq] at deg
  suffices (∀ w ∈ run hp row he hu xs, Dyadic w) ∧
      Correct P.natDegree P ε (run hp row he hu xs) by
    obtain ⟨_,len,roots⟩ := product_spec (leadingCoeff_ne_zero.mpr hp) (run hp row he hu xs)
    exact ⟨this.1,this.2,len.trans this.2.length,roots⟩
  unfold run
  split
  · rename_i hn
    refine ⟨fun w hw => by rw [(List.mem_replicate.mp hw).2]; exact zero_dyadic,?_⟩
    have h := monomial ((active P).coeff 0) P.natTrailingDegree he
    rw [← eq_C_of_natDegree_eq_zero hn,active_eq] at h
    rwa [deg,hn,zero_add]
  · rename_i hn
    let plan := plan_exists (row.active hp) (active_zero hp) (Nat.pos_of_ne_zero hn) he hu
    let a := Classical.choose plan
    have spec := Classical.choose_spec plan
    have lead : (active P).coeff a.n ≠ 0 := by
      rw [show a.n = _ from spec.1,coeff_natDegree,leadingCoeff_ne_zero]
      exact nz
    let ys : Attempts a.n (active P) ε := spec.1.symm ▸ xs
    let fallback := fun _ : ys.findSome? id = none => Traversal.generate (active_zero hp) lead spec.2.2.2.2
    have budget : 1/(2:ℝ)^a.b ≤ ε := by
      rw [show a.b = _ from spec.2.1]; exact (bits_spec he hu).2.1
    have correct := solve_correct ys fallback P.natTrailingDegree
      (active_zero hp) lead spec.2.2.2.2 budget
    have len : a.n+P.natTrailingDegree = P.natDegree := by rw [show a.n = _ from spec.1,← deg]
    rw [len,active_eq] at correct
    exact ⟨solve_dyadic ys fallback _,correct⟩

/-- Theorem 4.1, correctness of step 6 of Algorithm 1. The empty
list disables optional attempts. The caller supplies no search trace. -/
theorem recovery_correct {P : ℂ[X]} (hp : P ≠ 0) (row : BinaryRow P) {ε : ℝ}
    (he : 0 < ε) (hu : ε < 1) :
    let z := run hp row he hu []
    (∀ w ∈ z, Dyadic w) ∧ Correct P.natDegree P ε z ∧
      (product P.leadingCoeff z).natDegree = P.natDegree ∧
      (product P.leadingCoeff z).roots = (z : Multiset ℂ) :=
  run_correct hp row he hu []

private lemma cast_empty {n m : ℕ} {p : ℂ[X]} {ε : ℝ} (eq : n = m) :
    (eq ▸ ([] : Attempts n p ε) : Attempts m p ε) = [] := by
  subst m; rfl

/-- Theorem 4.1, precision of the same recovery output. It meets the
internal target `2^(-b)` even when the tolerance is not a power of two. -/
theorem recovery_precision {P : ℂ[X]} (hp : P ≠ 0) (row : BinaryRow P) {ε : ℝ}
    (he : 0 < ε) (hu : ε < 1) :
    Correct P.natDegree P (1/2^bits he) (run hp row he hu []) := by
  have nz : active P ≠ 0 := by intro e; exact active_zero hp (by simp [e])
  have deg := natDegree_X_pow_mul P.natTrailingDegree nz
  rw [active_eq] at deg
  have pos : 0 < (1:ℝ)/2^bits he := by positivity
  unfold run
  split
  · rename_i hn
    have h := monomial ((active P).coeff 0) P.natTrailingDegree pos
    rw [← eq_C_of_natDegree_eq_zero hn,active_eq] at h
    rwa [deg,hn,zero_add]
  · rename_i hn
    let plan := plan_exists (row.active hp) (active_zero hp) (Nat.pos_of_ne_zero hn) he hu
    let a := Classical.choose plan
    have spec := Classical.choose_spec plan
    have lead : (active P).coeff a.n ≠ 0 := by
      rw [show a.n = _ from spec.1,coeff_natDegree,leadingCoeff_ne_zero]
      exact nz
    let s := Traversal.generate (active_zero hp) lead spec.2.2.2.2
    have budget : 1/(2:ℝ)^a.b ≤ 1/2^bits he := by rw [show a.b = _ from spec.2.1]
    obtain ⟨len,bound⟩ := s.sound (active_zero hp) lead spec.2.2.2.2 budget
    have h := restore len pos bound P.natTrailingDegree
    rw [show a.n+P.natTrailingDegree = P.natDegree by rw [show a.n = _ from spec.1,← deg],
      active_eq] at h
    dsimp only
    rw [cast_empty (p:=active P) (ε:=ε) spec.1.symm]
    exact h

end CertifiedRoots.AllRoots
