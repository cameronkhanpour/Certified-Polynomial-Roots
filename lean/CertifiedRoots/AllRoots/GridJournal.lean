import CertifiedRoots.AllRoots.GridSelect

/-! Gather all selection marks, accounting for the same visits that
produce each shift certificate. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Grid
open Polynomial Finset DyadicRecovery DyadicRecovery.Endpoint Traversal
open scoped Classical
variable {a : Plan.Input} {g : ℕ}

def journal (a : Plan.Input) (g E : ℕ) (hv : a.Valid g)
    (V : Fin (a.charts g) → ℂ[X]) (chart : ∀ c, Chart a g (V c)) :
    Journal a g :=
  let f := fun c => (selectTree (chart c) E).branch
  let raw := univ.biUnion fun c => marks (chart c) E
  {
    records := (raw.image (fun t => ((2:ℤ)^g-t).toNat)).toList
    depth := a.D g
    limit := by have := hv.selector; omega
    visits := fun c k => (cells (f c) k).card
    initial := by intro c; simp [cells]
    split := fun c k _ => ⟨_,Work.pass_level (selectTree (chart c) E).pass k,
      children_count (f c) k⟩
    count := by
      rw [length_toList,mul_sum]
      exact card_image_le.trans (card_biUnion_le.trans
        (sum_le_sum fun c _ => marks_card (chart c) E))
  }

theorem recorded (E : ℕ) (hv : a.Valid g) (V : Fin (a.charts g) → ℂ[X])
    (chart : ∀ c, Chart a g (V c)) (c : Fin (a.charts g)) (t : ℤ)
    (ht : valid g t) (hm : t ∈ marks (chart c) E) :
    t ∈ (journal a g E hv V chart).used := by
  unfold Journal.used journal
  simp only [toList_toFinset]
  refine mem_image.mpr ⟨_,mem_image.mpr ⟨t,mem_biUnion.mpr ⟨c,mem_univ _,hm⟩,rfl⟩,?_⟩
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr ht.2),sub_sub_cancel]

end CertifiedRoots.AllRoots.Grid
