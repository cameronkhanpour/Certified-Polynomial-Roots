import CertifiedRoots.DyadicRecovery.Boxes

/-!
# Duplicate filtering and completeness

Each candidate carries a witness root for the proof. The index predicate
only looks at dyadic scales and the two coordinate boxes of the candidate
and the stored point. The actual data structure can discard the witnesses.
-/

namespace CertifiedRoots.DyadicRecovery.Boxes

open Polynomial
noncomputable section

variable {q : ℂ[X]} {ρ δ : ℝ}

/-- δ is the common mesh of the returned point coordinates. -/
structure Entry (q : ℂ[X]) (ρ δ : ℝ) where
  z : ℂ
  x : ℂ
  k : ℕ
  root : q.IsRoot z
  rep : Rep ρ z x
  scale : Scale (2^k*δ) x

def Hit (a b : Entry q ρ δ) : Prop :=
  a.k ≤ b.k+1 ∧ b.k ≤ a.k+1 ∧ Neighbors ρ (2^b.k*δ) a.x b.x

structure Regular (q : ℂ[X]) (ρ δ : ℝ) : Prop where
  mesh : 0 < δ
  pos : 0 < ρ
  small : ρ ≤ 1
  sep : ∀ z w : ℂ, q.IsRoot z → q.IsRoot w → z ≠ w →
    1024*ρ*max ‖z‖ ‖w‖ < ‖z-w‖

lemma hit_iff (reg : Regular q ρ δ) (a b : Entry q ρ δ) :
    Hit a b ↔ a.z = b.z := by
  constructor
  · intro h
    exact no_false_match a.rep b.rep b.scale reg.pos reg.small
      (reg.sep _ _ a.root b.root) h.2.2
  · intro h
    have hb : Rep ρ a.z b.x := h.symm ▸ b.rep
    obtain ⟨h₁,h₂,h₃⟩ := find_duplicate a.rep hb a.scale b.scale reg.pos reg.small
    exact ⟨(consecutive δ reg.mesh h₁ h₂).1, (consecutive δ reg.mesh h₁ h₂).2, h₃⟩

/-- Search the active keys and retain exactly one point on a miss. -/
def insertPoint (s : List (Entry q ρ δ)) (a : Entry q ρ δ) :=
  open Classical in
  if ∃ b ∈ s, Hit a b then s else a :: s

def collect (xs : List (Entry q ρ δ)) := xs.foldl insertPoint []

lemma was_seen (reg : Regular q ρ δ) (s : List (Entry q ρ δ)) (a : Entry q ρ δ) :
    (∃ b ∈ s, Hit a b) ↔ a.z ∈ s.map Entry.z := by
  simp only [hit_iff reg, List.mem_map]
  exact ⟨fun ⟨b,hb,h⟩ => ⟨b,hb,h.symm⟩, fun ⟨b,hb,h⟩ => ⟨b,hb,h.symm⟩⟩

theorem insert_rule (reg : Regular q ρ δ) (s : List (Entry q ρ δ)) (a : Entry q ρ δ)
    (hs : (s.map Entry.z).Nodup) :
    ((insertPoint s a).map Entry.z).Nodup ∧
    ∀ z, z ∈ (insertPoint s a).map Entry.z ↔ z ∈ s.map Entry.z ∨ z = a.z := by
  unfold insertPoint
  split
  next h =>
    have ha := (was_seen reg s a).mp h
    exact ⟨hs,fun _ => ⟨Or.inl,fun h => h.elim id (fun e => e.symm ▸ ha)⟩⟩
  next h =>
    have ha := mt (was_seen reg s a).mpr h
    exact ⟨by simpa using And.intro ha hs,fun _ => by simp [or_comm]⟩

theorem index_rule (reg : Regular q ρ δ) (xs s : List (Entry q ρ δ))
    (hs : (s.map Entry.z).Nodup) :
    ((xs.foldl insertPoint s).map Entry.z).Nodup ∧
    ∀ z, z ∈ (xs.foldl insertPoint s).map Entry.z ↔
      z ∈ s.map Entry.z ∨ z ∈ xs.map Entry.z := by
  induction xs generalizing s with
  | nil => simp [hs]
  | cons a xs ih =>
    obtain ⟨hd,he⟩ := insert_rule reg s a hs
    obtain ⟨hd',he'⟩ := ih _ hd
    refine ⟨hd',fun z => ?_⟩
    rw [List.foldl_cons, he', he, List.map_cons, List.mem_cons, or_assoc]

theorem collect_rule (reg : Regular q ρ δ) (xs : List (Entry q ρ δ)) :
    ((collect xs).map Entry.z).Nodup ∧
    ∀ z, z ∈ (collect xs).map Entry.z ↔ z ∈ xs.map Entry.z := by
  simpa [collect] using index_rule reg xs [] (by simp)

def witnesses (s : List (Entry q ρ δ)) : Multiset ℂ := ↑(s.map Entry.z)

theorem subroots (reg : Regular q ρ δ) (hq : q ≠ 0) (xs : List (Entry q ρ δ)) :
    witnesses (collect xs) ≤ q.roots := by
  have h : (witnesses (collect xs)).Nodup := (collect_rule reg xs).1
  refine (Multiset.le_iff_subset h).mpr ?_
  intro z hz
  change z ∈ (collect xs).map Entry.z at hz
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
  exact (mem_roots hq).mpr a.root

/-- An exhaustive stream, or a prefix at the degree stop, recovers the
exact multiset. A prefix of length n *before* filtering is insufficient. -/
theorem finish (reg : Regular q ρ δ) (hq : q ≠ 0)
    (hs : ∀ z, q.IsRoot z → ¬ (derivative q).IsRoot z)
    (xs : List (Entry q ρ δ))
    (hd : (collect xs).length = q.natDegree ∨
          ∀ z, q.IsRoot z → ∃ a ∈ xs, a.z = z) :
    witnesses (collect xs) = q.roots := by
  classical
  have hle := subroots reg hq xs
  rcases hd with hd|hd
  · refine Multiset.eq_of_le_of_card_le hle ?_
    simpa [witnesses, hd] using card_roots' q
  · have hn : q.roots.Nodup := by
      refine Multiset.nodup_iff_count_le_one.mpr fun z => ?_
      rw [count_roots]
      exact le_of_not_gt fun h =>
        let u := (one_lt_rootMultiplicity_iff_isRoot hq).mp h
        hs _ u.1 u.2
    refine le_antisymm hle ((Multiset.le_iff_subset hn).mpr ?_)
    intro z hz
    exact (collect_rule reg xs).2 z |>.mpr (List.mem_map.mpr (hd z (isRoot_of_mem_roots hz)))

end
end CertifiedRoots.DyadicRecovery.Boxes
