import CertifiedRoots.DyadicRecovery.Later

/-!
# Both endpoint grids with different marked positions

The second search has no independence assumption. Its tree, depth and
marks can depend on the first selected index. This statement only
requires packing witnesses on that grid and the five-mark bound.
-/

namespace CertifiedRoots.DyadicRecovery.Endpoint

open Finset Packing

structure Marking (a : Plan.Input) (g : ℕ) where
  depth : ℕ
  limit : depth ≤ a.m g + 7
  visits : Fin (a.charts g) → ℕ → ℕ
  marks : Fin (a.charts g) → Finset ℤ
  initial : ∀ c, visits c 0 ≤ 1
  split : ∀ c i, i < depth → ∃ s, Level (a.degree g) s ∧ visits c (i+1) ≤ 4*s.card
  bound : ∀ c, (marks c).card ≤ 5*∑ i ∈ range (depth+1), visits c i

def Marking.used {a g} (m : Marking a g) := Finset.univ.biUnion m.marks

variable (a : Plan.Input)

theorem choices :
    ∃ g, a.Run (a.n.size+1) g ∧ a.Valid g ∧
      ∀ m : Marking a g, ∃ i, valid g i ∧ i ∉ m.used ∧
        ∀ m' : Marking a g, ∃ j, valid g j ∧ j ∉ m'.used := by
  obtain ⟨g,hg,hv,choose⟩ := a.both
  have candidate (m : Marking a g) : ∃ i, valid g i ∧ i ∉ m.used := by
    obtain ⟨i,h₀,h₁,hout⟩ := choose m.depth m.limit m.visits m.marks m.initial m.split m.bound
    exact ⟨i,⟨h₀,h₁⟩,hout⟩
  refine ⟨g,hg,hv,?_⟩
  intro m
  obtain ⟨i,hi,ho⟩ := candidate m
  exact ⟨i,hi,ho,candidate⟩

end CertifiedRoots.DyadicRecovery.Endpoint
