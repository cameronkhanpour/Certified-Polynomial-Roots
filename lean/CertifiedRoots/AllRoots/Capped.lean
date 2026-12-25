import CertifiedRoots.AllRoots.ResourceBounds

/-! The optional part of the solver acts on the active row. For fixed
format, tolerance and degree cutoff there are only finitely many such
rows. This gives a uniform bound on any fixed, terminating policy's
charges, even if the original input has arbitrarily many exact zeros. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Capped
open Polynomial

private theorem components : {x | Component 1074 1024 x}.Finite := by
  let f := fun z : ℤ × ℕ => (z.1:ℝ) * 2^z.2 / 2^1074
  refine (((Set.finite_Icc (-(2^53):ℤ) (2^53)).prod
    (Set.finite_Iic (2045:ℕ))).image f).subset ?_
  rintro x ⟨m,k,hm,hk,eq⟩
  obtain ⟨lo,hi⟩ := abs_lt.mp hm
  exact ⟨(m,k),⟨⟨lo.le,hi.le⟩,by show k ≤ 2045; omega⟩,eq.symm⟩

private theorem alphabet :
    {z : ℂ | Component 1074 1024 z.re ∧ Component 1074 1024 z.im}.Finite := by
  refine ((components.prod components).image
    (fun z : ℝ × ℝ => (z.1:ℂ) + z.2 * Complex.I)).subset ?_
  exact fun z hz => ⟨(z.re,z.im),hz,Complex.re_add_im z⟩

private lemma integer_component (m : ℤ) (hm : |m| < 2^53) :
    Component 1074 1024 m := by
  exact ⟨m,1074,hm,by decide,(mul_div_cancel_right₀ _ (by positivity)).symm⟩

private lemma zero_component : Component 1074 1024 0 := by
  simpa using integer_component 0 (by norm_num)

/-- Finiteness covers all rows below the cap, including zero-padded rows. -/
theorem rows_finite (D : ℕ) : {p : ℂ[X] | BinaryRow p ∧ p.natDegree ≤ D}.Finite := by
  let A := {z : ℂ | Component 1074 1024 z.re ∧ Component 1074 1024 z.im}
  let : Finite A := alphabet.to_subtype
  let f := fun p : ℂ[X] => fun i : Fin (D+1) => p.coeff i
  let g := fun v : Fin (D+1) → A => fun i => (v i).val
  refine Set.Finite.of_injOn (f:=f) ?_ ?_ (Set.finite_range g)
  · rintro p ⟨hr,_⟩
    have h (i : Fin (D+1)) : p.coeff i ∈ A := by
      by_cases h : i.val ≤ p.natDegree
      · exact hr _ h
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h)]
      exact ⟨by simpa using zero_component,by simpa using zero_component⟩
    exact ⟨fun i => ⟨_,h i⟩,rfl⟩
  · rintro p ⟨_,hp⟩ q ⟨_,hq⟩ eq
    ext i
    by_cases hi : i ≤ D
    · exact congrFun eq ⟨i,by omega⟩
    rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i),
      coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i)]

/-- The original degree can be larger than the active degree. -/
abbrev Row (n : ℕ) := {p : ℂ[X] // p ≠ 0 ∧ BinaryRow p ∧ p.natDegree = n}

instance (n : ℕ) : Finite (Row n) :=
  ((rows_finite n).subset (t:={p : ℂ[X] | p ≠ 0 ∧ BinaryRow p ∧ p.natDegree = n})
    fun _ h => ⟨h.2.1,h.2.2.le⟩).to_subtype

/-- A concrete family for the lower bound. Its active degree is the
input degree, independently of the solver's acceptance decisions. -/
def binomial (n : ℕ) : Row n := by
  have h1 : Component 1074 1024 1 := by simpa using integer_component 1 (by norm_num)
  have h2 : Component 1074 1024 2 := by simpa using integer_component 2 (by norm_num)
  have c : (X^n + C (1:ℂ)).coeff 0 ≠ 0 := by
    rw [coeff_add,coeff_X_pow,coeff_C_zero]
    split <;> norm_num
  refine ⟨X^n+C 1,fun h => c (by rw [h,coeff_zero]),?_,natDegree_X_pow_add_C⟩
  intro i _
  rw [coeff_add,coeff_X_pow,coeff_C]
  have h0 := zero_component
  split_ifs <;> norm_num <;> simp_all only [and_self]

lemma binomial_degree (n : ℕ) : (active (binomial n).val).natDegree = n := by
  have h : (binomial n).val.natTrailingDegree = 0 := by
    apply natTrailingDegree_eq_zero.mpr
    right
    change (X^n + C (1:ℂ)).coeff 0 ≠ 0
    rw [coeff_add,coeff_X_pow,coeff_C_zero]
    split <;> norm_num
  have e := active_eq (binomial n).val
  rw [h,pow_zero,one_mul] at e
  rw [e,(binomial n).property.2.2]

inductive Resource where
  | words | indexed | live

/-- Charges for the attempts actually made, ending at the first success
or after all refusals. Successful attempts carry their test evidence. -/
structure Early (p : ℂ[X]) (ε : ℝ) where
  attempts : Attempts p.natDegree p ε
  charge : Resource → ℕ

abbrev Policy (ε : ℝ) := (p : ℂ[X]) → Early p ε

variable {ε : ℝ} (D : ℕ) (policy : Policy ε)

def dispatch (p : ℂ[X]) : Early p ε :=
  if 0 < p.natDegree ∧ p.natDegree ≤ D then policy p else ⟨[],fun _ => 0⟩

lemma uniform (r : Resource) : ∃ B : ℕ, ∀ p : ℂ[X], BinaryRow p →
    (dispatch D policy p).charge r ≤ B := by
  obtain ⟨B,h⟩ := ((rows_finite D).image (fun p => (policy p).charge r)).bddAbove
  refine ⟨B,fun p row => ?_⟩
  unfold dispatch
  split
  · next e => exact h ⟨p,⟨row,e.2⟩,rfl⟩
  · exact Nat.zero_le _

variable (he : 0 < ε) (hu : ε < 1) {n : ℕ}

def points (x : Row n) :=
  run x.property.1 x.property.2.1 he hu (dispatch D policy (active x.val)).attempts

theorem correct (x : Row n) :
    let z := points D policy he hu x
    let Q := product x.val.leadingCoeff z
    (∀ w ∈ z, Dyadic w) ∧ Correct n x.val ε z ∧ Q.natDegree = n ∧
      Q.roots = (z : Multiset ℂ) := by
  have h := run_correct x.property.1 x.property.2.1 he hu
    (dispatch D policy (active x.val)).attempts
  simpa only [points,x.property.2.2] using h

private lemma cast_decline {p : ℂ[X]} {k l : ℕ} {xs : Attempts k p ε}
    (eq : k = l) (h : xs.findSome? id = none) :
    (eq ▸ xs : Attempts l p ε).findSome? id = none := by
  subst l
  exact h

private lemma solve_decline {p : ℂ[X]} {a : DyadicRecovery.Plan.Input}
    (xs : Attempts a.n p ε) (restart : xs.findSome? id = none → Search a p)
    (m : ℕ) (h : xs.findSome? id = none) :
    solve a xs restart m = (restart h).points ++ List.replicate m 0 := by
  unfold solve
  split
  · next e => simp [h] at e
  · rfl

/-- The same refusal predicate used to charge the recovery sweeps
selects the recovery output, including the exact origin factors. -/
theorem declined (x : Row n)
    (h : (dispatch D policy (active x.val)).attempts.findSome? id = none) :
    points D policy he hu x = run x.property.1 x.property.2.1 he hu [] := by
  unfold points run
  split
  · rfl
  · dsimp only
    rw [solve_decline _ _ _ (cast_decline _ h),
      solve_decline _ _ _ (cast_decline _ (xs:=[]) rfl)]

end CertifiedRoots.AllRoots.Capped
