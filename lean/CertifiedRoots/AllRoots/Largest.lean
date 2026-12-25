import CertifiedRoots.AllRoots.Estimates

/-! The threshold certificate implies every top-k comparison, including
ties, without a sortedness or a maximizing-set hypothesis. -/
noncomputable section
namespace CertifiedRoots.AllRoots

open Finset Polynomial DyadicRecovery.Rows

theorem cutoff {n : ℕ} {a : Finset ℕ} (ha : a ⊆ range (n+1))
    (ne : a.Nonempty) (f : ℕ → ℝ)
    (h : ∀ b ⊆ range (n+1), b.card = a.card → ∑ i ∈ b, f i ≤ ∑ i ∈ a, f i) :
    ∃ j ∈ a, (∀ i ∈ a, f j ≤ f i) ∧ ∀ i ∈ range (n+1), i ∉ a → f i ≤ f j := by
  obtain ⟨j,hj,lo⟩ := exists_min_image a f ne
  refine ⟨j,hj,lo,?_⟩
  intro i hi out
  let b := a.erase j
  have ni : i ∉ b := fun hb => out (mem_erase.mp hb).2
  have sub : insert i b ⊆ range (n+1) := insert_subset hi ((erase_subset j a).trans ha)
  have len : (insert i b).card = a.card := by
    rw [card_insert_of_notMem ni,card_erase_of_mem hj]
    have := card_pos.mpr ne
    omega
  have le := h _ sub len
  rw [sum_insert ni,← add_sum_erase a f hj] at le
  exact le_of_add_le_add_right le

/-- Equation (1.2) of the preprint. For each positive scale and each
cardinality, the threshold formulation of `Stable` bounds the sum of
the largest weighted errors, including ties. -/
theorem Stable.largest {n : ℕ} {p q : ℂ[X]} {ε R : ℝ}
    (h : Stable n p q ε) (he : 0 ≤ ε) (hr : 0 < R) {k : ℕ} (hk : k ≤ n+1) :
    ∃ a ⊆ range (n+1), a.card = k ∧
      (∀ b ⊆ range (n+1), b.card = k → ∑ i ∈ b, wt R p i ≤ ∑ i ∈ a, wt R p i) ∧
      ∀ s ⊆ range (n+1), s.card = k →
        ∑ i ∈ s, wt R (q-p) i ≤ ε * ∑ i ∈ a, wt R p i := by
  have hn : ((range (n+1)).powersetCard k).Nonempty :=
    ⟨range k,mem_powersetCard.mpr ⟨range_mono hk,card_range _⟩⟩
  obtain ⟨a,ha,hi⟩ := exists_max_image _ (fun b => ∑ i ∈ b, wt R p i) hn
  obtain ⟨sub,len⟩ := mem_powersetCard.mp ha
  have high (b) (hb : b ⊆ range (n+1)) (eq : b.card = k) :=
    hi b (mem_powersetCard.mpr ⟨hb,eq⟩)
  refine ⟨a,sub,len,high,?_⟩
  intro s hs eq
  rcases a.eq_empty_or_nonempty with rfl | ne
  · have emp := card_eq_zero.mp (eq.trans len.symm)
    simp [emp]
  obtain ⟨j,_,lo,rest⟩ := cutoff sub ne (wt R p)
    (fun b hb hbk => high b hb (hbk.trans len))
  exact h.top he hr hs sub (eq.trans len.symm) (pos hr p j) lo rest

end CertifiedRoots.AllRoots
