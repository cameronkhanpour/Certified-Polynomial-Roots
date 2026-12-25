import CertifiedRoots.DyadicRecovery.Index
import CertifiedRoots.DyadicRecovery.Transfer
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# From emitted candidates to the two coefficient bounds

The theorem uses the polynomial of the endpoint changes. It does not
assume a factorization of that polynomial, a permutation of the returned
list, or either a priori error bound on its reconstructed coefficients.
-/

namespace CertifiedRoots.DyadicRecovery.Boxes

open Polynomial FastStage2 TropicalStage1
noncomputable section

variable {q : ℂ[X]} {ρ δ : ℝ} {n : ℕ}

def row (s : List (Entry q ρ δ)) (h : s.length = n) (f : Entry q ρ δ → ℂ) (i : Fin n) :=
  f (s.get ⟨i.val,by rw [h]; exact i.isLt⟩)

theorem row_product (s : List (Entry q ρ δ)) (h : s.length = n)
    (he : witnesses s = q.roots) :
    prodPoly q.leadingCoeff (row s h Entry.z) = q := by
  subst n
  have hf := (IsAlgClosed.splits q).eq_prod_roots
  rw [← he, witnesses, Multiset.map_coe, Multiset.prod_coe, List.map_map] at hf
  unfold prodPoly row
  simp only [List.get_eq_getElem]
  rw [Fin.prod_univ_fun_getElem s (fun a => (X-C a.z : ℂ[X]))]
  exact hf.symm

/-- q is the *normalized* nearby polynomial. The entrance conditions
on the candidate stream are either reaching the early stop, or
presenting at least one representative per zero after all charts.
The same emitted root may be represented arbitrarily many times. -/
theorem completed {b B T : ℕ}
    (hn : 0 < n) (ht : n < 2^T) (hB : b+2*T+2 ≤ B)
    {g : ℕ → ℝ} (hg : IsDiscreteConcave n g)
    (p : ℂ[X]) (ha : ∀ k ≤ n, ‖p.coeff k‖ ≤ Real.exp (g k))
    (h₀ : p.coeff 0 ≠ 0) (t : ℕ → ℝ)
    (ht0 : ∀ k ≤ n, 0 ≤ t k) (ht1 : ∀ k ≤ n, t k ≤ 1/(2:ℝ)^(b+3))
    (hq : q.natDegree = n)
    (hc : ∀ k ≤ n, q.coeff k = (((1+t k)/(1+t n) : ℝ) : ℂ) * p.coeff k)
    (hs : ∀ z, q.IsRoot z → ¬ (derivative q).IsRoot z)
    (reg : Regular q (1/(2:ℝ)^B) δ)
    (xs : List (Entry q (1/(2:ℝ)^B) δ))
    (hd : (collect xs).length = n ∨ ∀ z, q.IsRoot z → ∃ a ∈ xs, a.z = z) :
    ∃ h : (collect xs).length = n,
      Near n g p (prodPoly (p.coeff n) (row (collect xs) h Entry.x)) (1/(2:ℝ)^b) := by
  have hne : q ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at hq
    omega
  have htpos (j : ℕ) (hj : j ≤ n) : 0 < 1+t j := by linarith [ht0 j hj]
  have hlead : q.leadingCoeff = p.coeff n := by
    rw [leadingCoeff, hq, hc _ le_rfl, div_self (htpos _ le_rfl).ne',
      Complex.ofReal_one, one_mul]
  have hz : ¬ q.IsRoot 0 := by
    rw [IsRoot.def, ← coeff_zero_eq_eval_zero, hc _ (Nat.zero_le n)]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (div_pos (htpos _ (Nat.zero_le n)) (htpos _ le_rfl)).ne') h₀
  have he := finish reg hne hs xs (by rwa [hq])
  have h : (collect xs).length = n := by
    have hh := congrArg Multiset.card he
    simpa [witnesses, IsAlgClosed.card_roots_eq_natDegree, hq] using hh
  have hf := row_product _ h he
  rw [hlead] at hf
  refine ⟨h,transfer hn ht hB hg p ha (row (collect xs) h Entry.z) _ ?_ ?_ t ht0 ht1 ?_⟩
  · intro i
    let a := (collect xs)[i.val]'(h.symm ▸ i.isLt)
    change a.z ≠ 0
    exact fun h => hz (h ▸ a.root)
  · intro i
    let a := (collect xs)[i.val]'(h.symm ▸ i.isLt)
    have hrep : ‖a.x-a.z‖ ≤ 1/(2:ℝ)^B/16 * ‖a.z‖ := a.rep
    exact hrep.trans (mul_le_mul_of_nonneg_right (div_le_self reg.pos.le (by norm_num))
      (norm_nonneg _))
  · rw [hf]
    exact hc

end
end CertifiedRoots.DyadicRecovery.Boxes
