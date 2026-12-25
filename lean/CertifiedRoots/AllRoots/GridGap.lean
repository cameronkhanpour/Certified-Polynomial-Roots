import CertifiedRoots.AllRoots.GridExclusion

/-! Reserve normalization and convolution error even after a strict
shortening. The degree in the Graeffe allowance is the stored degree. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Grid.Screening
open Polynomial Finset DyadicRecovery DyadicRecovery.Graeffe Traversal
variable {m d : ℕ} {e : ℝ} {p w : ℂ[X]}

private lemma size_margin (m : ℕ) : 12*m.size ≤ m+44 := by
  have aux (k : ℕ) : 12*(k+1) ≤ 2^k+44 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rcases lt_or_ge k 4 with h|h
      · interval_cases k <;> decide
      have hi : 16 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) h
      rw [pow_succ]
      omega
  by_cases h : 0 < m.size
  · have t := Nat.lt_size.mp (by omega : m.size-1 < m.size)
    have step := aux (m.size-1)
    omega
  omega

lemma sufficient (m : ℕ) : bits m+(m+9)/10+6 ≤ Work.decay m := by
  have := size_margin m
  unfold bits Work.decay
  omega

lemma mass_peak (hw : w.natDegree ≤ m) (hmd : m ≤ d)
    (far : ∀ z, w.eval z = 0 → 16 ≤ ‖z‖) :
    Shift.circle d 1 w.coeff ≤ 2*‖w.coeff 0‖*2^((m+9)/10) := by
  have lo : (1/2:ℝ)^((m+9)/10) ≤ (16/17:ℝ)^m := by
    refine le_trans (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) ≤ (16/17)^10) _) ?_
    rw [←pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hh := (mul_le_mul_of_nonneg_right lo
    (sum_nonneg (s:=range (m+1)) (fun i _ => norm_nonneg (w.coeff i)))).trans
      (distant_constant w hw far)
  rw [one_div_pow,one_div,inv_mul_le_iff₀ (by positivity)] at hh
  unfold Shift.circle Shift.mass
  simp only [one_pow,mul_one]
  have eq : ∑ i ∈ range (m+1), components (w.coeff i) =
      ∑ i ∈ range (d+1), components (w.coeff i) := by
    apply sum_subset (range_mono (by omega))
    intro i _ hi
    simp only [mem_range] at hi
    rw [coeff_eq_zero_of_natDegree_lt (hw.trans_lt (by omega))]
    simp [components]
  rw [←eq,mul_assoc,mul_comm ‖w.coeff 0‖]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num))
  rw [mul_sum]
  exact sum_le_sum fun i _ => by linarith [components_bound (w.coeff i),norm_nonneg (w.coeff i)]

theorem outer (hm : 1 ≤ m) (hw : w.natDegree ≤ m) (hmd : m ≤ d)
    (pos : 0 ≤ e) (small : e*2^Work.decay m ≤ 4*Shift.circle d 1 w.coeff)
    (far : ∀ z, w.eval z = 0 → 16 ≤ ‖z‖) : clear w m e := by
  have hc : w.coeff 0 ≠ 0 := by
    intro hz
    have h := far 0 (by rwa [←coeff_zero_eq_eval_zero])
    norm_num at h
  obtain ⟨hs,_,hi⟩ := Rounds.scaled _ hc
  have peak : Rounds.scale (w.coeff 0)*‖w.coeff 0‖ ≤ 4 := by
    rw [←abs_of_pos hs,←Real.norm_eq_abs,←Complex.norm_real,←norm_mul]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    obtain ⟨l,r⟩ := max_le_iff.mp hi
    linarith
  have denom := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (sufficient m)
  have bound := (mul_le_mul_of_nonneg_left denom pos).trans (small.trans
    (mul_le_mul_of_nonneg_left (mass_peak hw hmd far) (by norm_num)))
  refine final_pass hm hw hc pos ?_ far
  unfold allowance
  have step := mul_le_mul_of_nonneg_left bound hs.le
  rw [pow_add,pow_add] at step
  have peak' := mul_le_mul_of_nonneg_right peak (by positivity : 0 ≤ (2:ℝ)^((m+9)/10))
  field_simp
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^((m+9)/10) by positivity)
  linarith only [step,peak']

end CertifiedRoots.AllRoots.Grid.Screening
