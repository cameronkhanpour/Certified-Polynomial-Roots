import CertifiedRoots.AllRoots.Diagonals

/-! The quotient-algebra operator and a threshold proof of its top-k
bound. Split each coefficient into its part inside the disk of radius B
and its excess. The first part pays per test, the second per coefficient. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Sparse
open Finset
variable {n l : ℕ}

def operator (n : ℕ) (s : Finset ℕ) (w a : ℕ → ℂ) : Mat n :=
  ∑ l ∈ s, ∑ j ∈ range (n+1), tile n l j (w l * a j)

private lemma split_value (z : ℂ) {B : ℝ} (hb : 0 ≤ B) :
    ∃ x : ℂ, ‖x‖ ≤ B ∧ ‖z - x‖ = max (‖z‖-B) 0 := by
  by_cases h : ‖z‖ ≤ B
  · exact ⟨z,h,by simp [max_eq_right (sub_nonpos.mpr h)]⟩
  have hz : 0 < ‖z‖ := lt_of_le_of_lt hb (lt_of_not_ge h)
  have a : B / ‖z‖ ≤ 1 := (div_le_one hz).mpr (le_of_not_ge h)
  refine ⟨(B / ‖z‖) • z, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs,abs_of_nonneg (div_nonneg hb hz.le),
      div_mul_cancel₀ _ hz.ne']
  · conv_lhs => arg 1; arg 1; rw [← one_smul ℝ z]
    rw [← sub_smul,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr a),sub_mul,one_mul,div_mul_cancel₀ _ hz.ne',
      max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]

theorem operator_bound (s : Finset ℕ) (hs : s ⊆ range (n+1)) (w a : ℕ → ℂ)
    (hw : ∀ l, ‖w l‖ ≤ 1) {B : ℝ} (hb : 0 ≤ B) :
    ‖operator n s w a‖ ≤ scale n *
      (s.card * B + ∑ j ∈ range (n+1), max (‖a j‖-B) 0) := by
  choose x hx hy using fun j => split_value (a j) hb
  let y := fun j => a j - x j
  have eq : operator n s w a = operator n s w x + operator n s w y := by
    unfold operator
    rw [← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    ext p
    simp only [tile,WithLp.ofLp_toLp,PiLp.add_apply,y]
    split_ifs <;> ring
  rw [eq,mul_add]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ s, scale n * B := sum_le_sum fun l hl =>
        single_test (Nat.le_of_lt_succ (mem_range.mp (hs hl))) _ (hw l) _ hb hx
      _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
  · unfold operator
    rw [sum_comm,mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    rw [← hy]
    exact spike hs (Nat.le_of_lt_succ (mem_range.mp hj)) w hw (y j)

/-- A quotient by X-x satisfies a two-term recurrence. The same
recurrence works on a scaled row and needs no division by x. -/
structure Division (n : ℕ) (a b : ℕ → ℂ) (x : ℂ) : Prop where
  first : a 0 = -(x * b 0)
  next : ∀ j, a (j+1) = b j - x*b (j+1)
  last : b n = 0

variable {a b : ℕ → ℂ} {x : ℂ}

private theorem low (h : Division n a b x) (l : ℕ) :
    ∑ j ∈ range (l+1), a j * x^j = -(x * b l) * x^l := by
  induction l with
  | zero => simp [h.first]
  | succ l ih => rw [sum_range_succ,ih,h.next,pow_succ]; ring

private theorem high (h : Division n a b x) (hl : l ≤ n) :
    ∑ j ∈ Ico (l+1) (n+1), a j * x^(j-l) = x * b l := by
  have eq (k : ℕ) (hk : l ≤ k) :
      ∑ j ∈ Ico (l+1) (k+1), a j * x^(j-l) = x * b l - x * b k * x^(k-l) := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [sum_Ico_succ_top (by omega : l+1 ≤ k+1),ih,h.next,
        show k+1-l = (k-l)+1 by omega,pow_succ]
      ring
  simp [eq n hl,h.last]

private theorem eval_row (h : Division n a b x) (hl : l ≤ n) (c : Fin n) (w : ℂ) :
    (∑ j ∈ range (n+1), ∑ t : Fin n, tile n l j (w * a j) (c,t) * x^t.val) =
      x * b l * w * x^c.val := by
  rw [← sum_range_add_sum_Ico _ (Nat.succ_le_succ hl)]
  have f (j : ℕ) (hj : j ≤ n) := tile_row hl hj (w * a j) c (fun d => x^d)
  by_cases hc : c.val < l
  · rw [sum_eq_zero (s:=range (l+1)) (by
        intro j hj
        have hlj := Nat.le_of_lt_succ (mem_range.mp hj)
        rw [f j (hlj.trans hl)]
        simp [columns,not_lt.mpr hlj,not_le.mpr hc]),zero_add]
    rw [← high h hl,sum_mul,sum_mul]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨h1,h2⟩ := mem_Ico.mp hj
    rw [f j (Nat.le_of_lt_succ h2)]
    have h3 : l < j := h1
    simp [columns,h3,hc,show c.val+j-l = j-l+c.val by omega,pow_add]
    ring
  · rw [sum_eq_zero (s:=Ico (l+1) (n+1)) (by
        intro j hj
        obtain ⟨h1,h2⟩ := mem_Ico.mp hj
        rw [f j (Nat.le_of_lt_succ h2)]
        simp [columns,show l < j from h1,hc]),add_zero]
    calc
      _ = (∑ j ∈ range (l+1), a j * x^j) * (-w) * x^(c.val-l) := by
        rw [sum_mul,sum_mul]
        refine sum_congr rfl fun j hj => ?_
        have hlj := Nat.le_of_lt_succ (mem_range.mp hj)
        rw [f j (hlj.trans hl)]
        simp [columns,not_lt.mpr hlj,le_of_not_gt hc,c.isLt,
          show c.val+j-l = j+(c.val-l) by omega,pow_add]
        ring
      _ = _ := by
        rw [low h]
        conv_rhs => arg 2; rw [← Nat.add_sub_of_le (le_of_not_gt hc),pow_add]
        ring

theorem evaluate (h : Division n a b x) (s : Finset ℕ) (hs : s ⊆ range (n+1))
    (w : ℕ → ℂ) (c : Fin n) :
    ∑ t : Fin n, operator n s w a (c,t) * x^t.val =
      (∑ l ∈ s, x * b l * w l) * x^c.val := by
  simp only [operator,WithLp.ofLp_sum,Finset.sum_apply,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  rw [sum_comm]
  exact eval_row h (Nat.le_of_lt_succ (mem_range.mp (hs hl))) c (w l)

end CertifiedRoots.AllRoots.Sparse
