import CertifiedRoots.AllRoots.Links

/-! Graeffe exclusion for a stored row. The initial error carries the
translation and clipping bound, scaled by the same dyadic normalization
as the polynomial. The true degree can exceed the stored degree. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Grid.Screening
open Polynomial Finset DyadicRecovery DyadicRecovery.Graeffe Traversal
variable {m d : ℕ} {x : ℕ → ℂ} {e : ℝ} {p w : ℂ[X]}

def roundCharge (m : ℕ) (a : ℝ) := Rounds.grid (rowBits m) a + charge m

lemma charge_upper (m : ℕ) (a : ℝ) : roundCharge m a ≤ a + charge m := by
  unfold roundCharge Rounds.grid
  exact add_le_add ((div_le_iff₀ (by positivity)).mpr (Int.floor_le _)) le_rfl

lemma charge_lower (m : ℕ) (a : ℝ) (v : ℕ → ℂ) :
    a + DyadicRecovery.weight (fun i => Rounds.quant m (v i)-v i) m ≤ roundCharge m a := by
  have h := (abs_le.mp (Rounds.floor_err (rowBits m) a)).1
  unfold DyadicRecovery.weight roundCharge charge
  refine (add_le_add le_rfl (sum_le_card_nsmul _ _ (1/2^rowBits m+1/2^rowBits m)
    (fun j _ => add_le_add (Rounds.floor_err ..) (Rounds.floor_err ..)))).trans ?_
  rw [card_range,nsmul_eq_mul]
  push_cast
  have eq : (2*(m:ℝ)+3)/2^rowBits m =
      ((m:ℝ)+1)*(1/2^rowBits m+1/2^rowBits m) + 1/2^rowBits m := by ring
  rw [eq]
  linarith

def err (m : ℕ) (x : ℕ → ℂ) (e : ℝ) : ℕ → ℝ
  | 0 => roundCharge m e
  | i+1 => roundCharge m ((2*DyadicRecovery.weight (Rounds.rows m x i) m + err m x e i)*err m x e i)

def pass (m : ℕ) (x : ℕ → ℂ) (e : ℝ) (i : ℕ) :=
  DyadicRecovery.weight (Rounds.rows m x i) m - components (Rounds.rows m x i 0) +
    err m x e i < Rounds.size (Rounds.rows m x i 0)

def safe (m : ℕ) (x : ℕ → ℂ) (e : ℝ) (i : ℕ) :=
  (∀ j ≤ i, err m x e j ≤ 1/16) ∧
  (∀ j < i, DyadicRecovery.weight (Rounds.rows m x j) m < 2^(m+4*(m.size+6)+8))

def clear (w : ℂ[X]) (m : ℕ) (e : ℝ) :=
  1 ≤ m ∧ w.coeff 0 ≠ 0 ∧ ∃ i ≤ rounds m,
    safe m (normalized w).coeff (Rounds.scale (w.coeff 0)*e) i ∧
    pass m (normalized w).coeff (Rounds.scale (w.coeff 0)*e) i

lemma sound (hw : w.natDegree ≤ m) {i : ℕ} (h : pass m w.coeff e i)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : e < ‖w.eval z‖ := by
  by_contra! small
  let v := Rounds.rows m w.coeff
  have step (k : ℕ) : ∃ y : ℂ, ‖y‖ ≤ 1 ∧
      ‖(model (v k) m).eval y‖ ≤ err m w.coeff e k := by
    induction k with
    | zero =>
      refine ⟨z,hz,?_⟩
      rw [err]
      refine (norm_le_norm_sub_add _ (w.eval z)).trans ?_
      rw [add_comm]
      exact (add_le_add small (eval_discrepancy (v 0) w hw hz)).trans (charge_lower m e w.coeff)
    | succ k ih =>
      obtain ⟨y,hy,hv⟩ := ih
      have sq : ‖y^2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy
      refine ⟨y^2,sq,?_⟩
      let t := row (v k) m
      have he := (norm_nonneg _).trans hv
      have hn := eval_weight (v k) m (by simpa using hy : ‖-y‖ ≤ 1)
      have hx := DyadicRecovery.weight_nonneg (v k) m
      have ht : ‖(model t m).eval (y^2)‖ ≤
          (2*DyadicRecovery.weight (v k) m+err m w.coeff e k)*err m w.coeff e k := by
        rw [eval_row,norm_mul,mul_comm]
        exact mul_le_mul (by linarith) hv (norm_nonneg _) (by positivity)
      have gap := (eval_discrepancy (v (k+1)) (model t m) (model_degree ..) sq)
      have close : DyadicRecovery.weight (fun j => v (k+1) j-(model t m).coeff j) m =
          DyadicRecovery.weight (fun j => Rounds.quant m (t j)-t j) m :=
        sum_congr rfl fun j hj => by dsimp only; rw [model_coeff _ hj]; rfl
      rw [close] at gap
      rw [err]
      refine (norm_le_norm_sub_add _ ((model t m).eval (y^2))).trans ?_
      rw [add_comm]
      exact (add_le_add ht gap).trans (charge_lower m _ t)
  obtain ⟨y,hy,hy'⟩ := step i
  exact (no_zero (v i) m h hy).not_ge hy'

theorem inner (hp : p.natDegree ≤ d) (hw : w.natDegree ≤ m) (hm : m ≤ d)
    (close : Shift.circle d 32 (fun j => w.coeff j-p.coeff j) ≤ e)
    (test : clear w m e) : ∀ z, p.eval z = 0 → 1 < ‖z‖ := by
  obtain ⟨_,hc,i,_,_,test⟩ := test
  intro z hz
  by_contra! near
  have he := (ClearDisk.error z (hw.trans hm) hp (by linarith)).trans close
  rw [hz,sub_zero] at he
  have hs := (Rounds.scaled _ hc).1
  have deg : (normalized w).natDegree ≤ m := (natDegree_C_mul_le ..).trans hw
  apply (sound deg test near).not_ge
  rw [normalized,eval_mul,eval_C,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left he hs.le

theorem final_pass (hm : 1 ≤ m) (hw : w.natDegree ≤ m) (hc : w.coeff 0 ≠ 0)
    (low : 0 ≤ e) (high : Rounds.scale (w.coeff 0)*e ≤ allowance m/2)
    (far : ∀ z, w.eval z = 0 → 16 ≤ ‖z‖) : clear w m e := by
  let x := (normalized w).coeff
  let E := Rounds.scale (w.coeff 0)*e
  obtain ⟨hs,hl,hu⟩ := Rounds.scaled _ hc
  have hE : 0 ≤ E := mul_nonneg hs.le low
  have charge_le := (small_charges hm le_rfl 0 0).2
  have h0 : 1 ≤ Rounds.size (Rounds.rows m x 0 0) := by
    change 1 ≤ Rounds.size (Rounds.quant m ((normalized w).coeff 0))
    rw [normalized,coeff_C_mul]
    rcases le_max_iff.mp hl with a|b
    · exact le_max_of_le_left (Rounds.low _ a)
    · exact le_max_of_le_right (Rounds.low _ b)
  have h1 : Rounds.size (Rounds.rows m x 0 0) ≤ 2 := by
    change Rounds.size (Rounds.quant m ((normalized w).coeff 0)) ≤ 2
    rw [normalized,coeff_C_mul]
    exact max_le (Rounds.high _ (max_le_iff.mp hu).1) (Rounds.high _ (max_le_iff.mp hu).2)
  have h := exclusion_gap hm x (Rounds.rows m x) (err m x E)
    ((le_add_of_nonneg_left hE).trans (charge_lower m E x))
    ((charge_upper m E).trans (by unfold E; linarith)) h0 h1
    (fun i _ => charge_lower m _ (row (Rounds.rows m x i) m))
    (fun i _ => (charge_upper m _).trans (add_le_add le_rfl (charge_le.trans
      (half_le_self (by unfold allowance; positivity)))))
  suffices ∀ z, (model x m).eval z = 0 → 16 ≤ ‖z‖ by
    obtain ⟨kept,test⟩ := h.2 this
    exact ⟨hm,hc,_,le_rfl,⟨fun j hj => (kept j hj).1.le.trans (by norm_num),
      fun j hj => (kept j hj.le).2⟩,test⟩
  intro z hz
  have deg : (normalized w).natDegree ≤ m := (natDegree_C_mul_le ..).trans hw
  unfold x at hz
  rw [model_self deg,normalized,eval_mul,eval_C,mul_eq_zero,
    or_iff_right (Complex.ofReal_ne_zero.mpr hs.ne')] at hz
  exact far z hz

end CertifiedRoots.AllRoots.Grid.Screening
