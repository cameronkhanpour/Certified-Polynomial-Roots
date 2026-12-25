import CertifiedRoots.AllRoots.Estimates
import CertifiedRoots.DyadicRecovery.Selection

/-! Reconstruct the *same* dyadic output at every radius. The local
chart evidence and the selection journals are the interface to the
numerical and integer kernels. Neither a matching to the input roots
nor a global error estimate is required of those kernels. -/

noncomputable section
namespace CertifiedRoots.AllRoots
open Polynomial DyadicRecovery FastStage2
open DyadicRecovery.Oriented DyadicRecovery.Trace DyadicRecovery.Endpoint DyadicRecovery.Boxes DyadicRecovery.Assembly

private theorem assemble {n T D J : ℕ} {q : ℂ[X]} {b : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hn : 0 < n) (ht : n < 2^T) (hD : T+6 ≤ D)
    (hB : b+2*T+2 ≤ J+D+16)
    (p : ℂ[X])
    (h₀ : p.coeff 0 ≠ 0) (t : ℕ → ℝ)
    (ht0 : ∀ k ≤ n, 0 ≤ t k) (ht1 : ∀ k ≤ n, t k ≤ 1/(2:ℝ)^(b+3))
    (hq : q.natDegree = n)
    (hc : ∀ k ≤ n, q.coeff k = (((1+t k)/(1+t n) : ℝ) : ℂ) * p.coeff k)
    (xs : List (Entry q (1/(2:ℝ)^(J+D+16)) δ))
    (charts : ∀ z, q.IsRoot z →
       Nonempty (Evidence q n J D T (fun w => ∃ a ∈ xs, a.z = w) ((collect xs).length = n) z)) :
    ∃ h : (collect xs).length = n,
      Stable n p (prodPoly (p.coeff n) (Boxes.row (collect xs) h Entry.x)) (1/(2:ℝ)^b) := by
  have hn' : (n:ℝ) ≤ 2^D :=
    (show (n:ℝ) ≤ 2^T by exact_mod_cast ht.le).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have nzq (z : ℂ) (hz : q.IsRoot z) : z ≠ 0 := by
    rintro rfl
    rw [IsRoot.def,← coeff_zero_eq_eval_zero,hc _ (Nat.zero_le n)] at hz
    have hp : 0 < 1+t 0 := by linarith [ht0 _ (Nat.zero_le n)]
    have hp' : 0 < 1+t n := by linarith [ht0 _ le_rfl]
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hp hp').ne') h₀) hz
  have done (z : ℂ) (hz : q.IsRoot z) :=
    local_conclusion (Classical.choice (charts z hz)) hn' hD (nzq z hz) hz
  have reg : Regular q (1/(2:ℝ)^(J+D+16)) δ := by
    refine ⟨hδ,by positivity,?_,?_⟩
    · exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    · intro z w hz hw hne
      exact (done w hw).2.2 z (nzq z hz) hz hne
  have hne : q ≠ 0 := by
    intro eq
    rw [eq,natDegree_zero] at hq
    omega
  have he := finish reg hne (fun z hz => (done z hz).2.1) xs (by
    rw [hq]
    exact or_iff_not_imp_left.mpr (fun h z hz => (done z hz).1 h))
  have h : (collect xs).length = n := by
    have hh := congrArg Multiset.card he
    simpa [witnesses, IsAlgClosed.card_roots_eq_natDegree, hq] using hh
  have leading : q.leadingCoeff = p.coeff n := by
    have hp : 0 < 1+t n := by linarith [ht0 _ le_rfl]
    rw [leadingCoeff,hq,hc _ le_rfl,div_self hp.ne',Complex.ofReal_one,one_mul]
  have hf := row_product _ h he
  rw [leading] at hf
  refine ⟨h,of_control (η:=1/(2:ℝ)^(b+3)) (by positivity) ?_⟩
  intro R hR
  refine Rows.uniform hn ht hB p (Boxes.row (collect xs) h Entry.z) _ ?_ t ht0 ht1 ?_ hR
  · intro i
    let a := (collect xs)[i.val]'(h.symm ▸ i.isLt)
    exact a.rep.trans (mul_le_mul_of_nonneg_right
      (div_le_self reg.pos.le (by norm_num)) (norm_nonneg _))
  · rw [hf]
    exact hc

variable {a : Plan.Input}

/-- Every terminating execution of the capacity loop has the required
room. The existing planning theorem separately proves termination. -/
theorem final_grid {k g : ℕ} (r : a.Run k g) :
    k ≤ g ∧ a.Valid g ∧ a.blocked g < 2^(g-1) := by
  induction r with
  | done hv stop =>
    exact ⟨le_rfl,hv,(Nat.size_le.mp (show _ ≤ _ - 1 by
      unfold Plan.Input.needed at stop
      omega))⟩
  | step _ lt _ _ ih => exact ⟨lt.le.trans ih.1,ih.2⟩

/-- Quantifier order matters. A single grid is chosen before both
journals, then one list works for every scale and every threshold. -/
theorem recover {g : ℕ} (run : a.Run (a.n.size+1) g) {δ : ℝ} (hδ : 0 < δ) {p : ℂ[X]}
    (h0 : p.coeff 0 ≠ 0) (h1 : p.coeff a.n ≠ 0) (ha : Spread a p) :
    ∀ (front : Journal a g) (back : ℤ → Journal a g),
      let i := front.index
      let j := (back i).index
      let used := fun o : Bool => if o then (back i).used else front.used
      valid g i ∧ valid g j ∧
      ∀ xs : List (Entry (q a g p i j) (rho a g) δ),
        (∀ b z, (q a g p i j).IsRoot z → ‖point b z‖ ≤ 1 →
          Nonempty (Local a g p i j used (fun w => ∃ e ∈ xs, e.z=w)
            ((collect xs).length = a.n) b (point b z))) →
        ∃ h : (collect xs).length = a.n,
          Stable a.n p (prodPoly (p.coeff a.n) (Boxes.row (collect xs) h Entry.x))
            (1/(2:ℝ)^a.b) := by
  obtain ⟨hk,hv,capacity⟩ := final_grid run
  have hg : 0 < g := by omega
  intro front back i j used
  obtain ⟨hi,hoi,_⟩ := front.chosen hg hv capacity
  obtain ⟨hj,hoj,_⟩ := (back i).chosen hg hv capacity
  refine ⟨hi,hj,?_⟩
  intro xs charts
  have hD : a.n.size+6 ≤ a.C g := by unfold Plan.Input.C; split <;> omega
  have hB : a.b+2*a.n.size+2 ≤ a.J g+a.C g+16 := by
    unfold Plan.Input.J Plan.Input.high Plan.Input.C
    split <;> omega
  have he : ∀ b : Bool, (if b then j else i) ∉ used b := by
    intro b
    cases b
    · exact hoi
    · exact hoj
  apply assemble hδ a.positive (Nat.lt_size_self _) hD hB p h0
    (shift a.n (delta a g false i) (delta a g true j))
    (fun k _ => (perturbed a hi hj k).1) (fun k _ => (perturbed a hi hj k).2)
    (full_degree a.positive h1 (interval a hj true).1) (coeff_output a.positive) xs
  intro z hz
  obtain ⟨b,hb⟩ : ∃ b, ‖point b z‖ ≤ 1 := by
    by_cases h : ‖z‖ ≤ 1
    · exact ⟨false,h⟩
    · exact ⟨true,by simpa [point] using inv_le_one_of_one_le₀ (le_of_not_ge h)⟩
  exact ⟨Endpoint.evidence h0 h1 ha hi hj he z hb (Classical.choice (charts b z hz hb))⟩

end CertifiedRoots.AllRoots
