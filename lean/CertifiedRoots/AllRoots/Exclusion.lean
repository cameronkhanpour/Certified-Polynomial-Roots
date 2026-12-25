import CertifiedRoots.DyadicRecovery.LastSelection
import CertifiedRoots.AllRoots.Rounds

/-! The rounded Graeffe screen on a translated polynomial. Exclusion
can succeed at any round. A constant zero always refuses. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Traversal
open Polynomial Finset DyadicRecovery DyadicRecovery.Graeffe DyadicRecovery.Screen
variable {d : ℕ} {p : ℂ[X]}

def normalized (p : ℂ[X]) := C (↑(Rounds.scale (p.coeff 0)):ℂ) * p

def clear (p : ℂ[X]) (d : ℕ) :=
  1 ≤ d ∧ p.coeff 0 ≠ 0 ∧ ∃ i ≤ rounds d, Rounds.pass d (normalized p).coeff i

lemma model_self (hp : p.natDegree ≤ d) : model p.coeff d = p := by
  apply Polynomial.funext
  intro z
  rw [eval_model,eval_eq_sum_range' (Nat.lt_succ_of_le hp)]

lemma normalized_gap (hd : 1 ≤ d) (hp : p.natDegree ≤ d) (hc : p.coeff 0 ≠ 0) :
    (∀ i ≤ rounds d, Rounds.pass d (normalized p).coeff i →
      ∀ z : ℂ, ‖z‖ ≤ 1 → p.eval z ≠ 0) ∧
    ((∀ z : ℂ, p.eval z = 0 → 16 ≤ ‖z‖) → Rounds.pass d (normalized p).coeff (rounds d)) := by
  obtain ⟨hs,hl,hu⟩ := Rounds.scaled _ hc
  have deg : (normalized p).natDegree ≤ d := (natDegree_C_mul_le ..).trans hp
  have h := Rounds.gap hd (normalized p).coeff
    (by rw [normalized,coeff_C_mul]; exact hl) (by rw [normalized,coeff_C_mul]; exact hu)
  rw [model_self deg] at h
  have same (z : ℂ) : (normalized p).eval z = 0 ↔ p.eval z = 0 := by
    rw [normalized,eval_mul,eval_C,mul_eq_zero,or_iff_right (Complex.ofReal_ne_zero.mpr hs.ne')]
  exact ⟨fun i hi test z hz => mt (same z).mpr (h.1 i hi test z hz),
    fun far => h.2 fun z hz => far z ((same z).mp hz)⟩

theorem clear_inner (hp : p.natDegree ≤ d) (h : clear p d) :
    ∀ z : ℂ, p.eval z = 0 → 1 ≤ ‖z‖ := by
  obtain ⟨hd,hc,i,hi,pass⟩ := h
  intro z hz
  exact le_of_not_gt fun h => (normalized_gap hd hp hc).1 i hi pass z h.le hz

theorem clear_outer (hd : 1 ≤ d) (hp : p.natDegree ≤ d)
    (h : ∀ z : ℂ, p.eval z = 0 → 16 ≤ ‖z‖) : clear p d := by
  have hc : p.coeff 0 ≠ 0 := by
    intro hz
    have bad := h 0 (by rwa [← coeff_zero_eq_eval_zero])
    norm_num at bad
  exact ⟨hd,hc,_,le_rfl,(normalized_gap hd hp hc).2 h⟩

lemma shifted_degree (hp : p.natDegree ≤ d) (c : ℂ) (R : ℝ) :
    (shifted p c R).natDegree ≤ d := by
  rw [shifted,natDegree_comp]
  have h : (C c + C (R:ℂ)*X).natDegree ≤ 1 :=
    (natDegree_add_le ..).trans (by
      exact max_le (by simp) ((natDegree_C_mul_le ..).trans (by simp)))
  exact (Nat.mul_le_mul hp h).trans (by simp)

lemma derivative_degree (hp : p.natDegree ≤ d) :
    (derivative p).natDegree ≤ d := (natDegree_derivative_le p).trans (by omega)

/-- Downward component floors, expressed in the original scale. -/
def score (p : ℂ[X]) (d B : ℕ) :=
  ∑ j ∈ range (d+1),
    (⌊components ((derivative p).coeff j)*(1/64)^j / (1/(2:ℝ)^B)⌋:ℝ)*(1/2^B)

theorem score_row (hp : p.natDegree ≤ d) (B : ℕ) :
    Row (derivative p) d (derivative p).coeff (1/64) (score p d B) 0
      (((d+1:ℕ):ℝ)*(1/2^B)) := by
  have h := Screen.down (k:=d+1)
    (c:=fun j => components ((derivative p).coeff j)*(1/64)^j)
    (by positivity : 0 < (1:ℝ)/2^B)
  exact ⟨derivative_degree hp,by norm_num,by simp [weight,components],h.1,h.2⟩

theorem split_near (hp : p.natDegree ≤ d) (hd : 1 ≤ d)
    {c : ℂ} {s : ℝ} (hs : 0 < s)
    (no : ¬clear (derivative (shifted p c (128*s))) d) :
    ∃ z, (derivative p).eval z = 0 ∧ ‖z-c‖ ≤ 640*(4*s) := by
  obtain ⟨z,hz,small⟩ := not_forall.mp
    (mt (clear_outer hd (derivative_degree (shifted_degree hp c (128*s)))) no) |>.imp
      (fun _ h => not_imp.mp h)
  rw [shifted,derivative_comp,eval_mul,eval_comp] at hz
  simp [hs.ne'] at hz
  refine ⟨c+↑(128*s:ℝ)*z,by simpa using hz,?_⟩
  rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  nlinarith [lt_of_not_ge small]

end CertifiedRoots.AllRoots.Traversal
