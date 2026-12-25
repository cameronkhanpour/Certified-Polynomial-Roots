import CertifiedRoots.BoundsScalar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Short additive chunks. The omitted binomial terms decrease by
at least a factor of two after the first retained difference. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Orbit
open Finset Bounds.Scalar

def turn (s : ℕ) := Complex.exp (Complex.I * ((2*Real.pi/s:ℝ):ℂ))

lemma turn_norm (s : ℕ) : ‖turn s‖ = 1 := by
  rw [turn,mul_comm,Complex.norm_exp_ofReal_mul_I]

lemma turn_size {s : ℕ} (hs : 0 < s) : ‖turn s - 1‖ ≤ 7/(s:ℝ) := by
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*Real.pi/s)).trans ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (by linarith [Real.pi_lt_d2]) (by positivity)

def term (t : ℕ) (w : ℝ) (j : ℕ) := (t.choose j:ℝ)*w^j

private lemma tail {t d : ℕ} {w : ℝ} (hw : 0 ≤ w) (ht : t*w ≤ 1) (hd : 0 < d) (l : ℕ) :
    ∑ i ∈ range l, term t w (d+i) ≤ 2*term t w d := by
  have step (j : ℕ) (hj : d ≤ j) : 2*term t w (j+1) ≤ term t w j := by
    have eq : (t.choose (j+1):ℝ)*((j:ℝ)+1) = (t.choose j:ℝ)*(↑(t-j:ℕ):ℝ) :=
      by exact_mod_cast Nat.choose_succ_right_eq t j
    have hi : (2:ℝ) ≤ j+1 := by exact_mod_cast (show 2 ≤ j+1 by omega)
    have hk : (↑(t-j:ℕ):ℝ)*w ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) hw).trans ht
    calc
      _ ≤ (j+1:ℝ)*term t w (j+1) := mul_le_mul_of_nonneg_right hi (by unfold term; positivity)
      _ = term t w j * ((↑(t-j:ℕ):ℝ)*w) := by
        unfold term
        rw [pow_succ]
        linear_combination (w^j*w)*eq
      _ ≤ _ := mul_le_of_le_one_right (by unfold term; positivity) hk
  have h : (∑ i ∈ range l, term t w (d+i)) + 2*term t w (d+l) ≤ 2*term t w d := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [sum_range_succ,← Nat.add_assoc]
      linarith [step (d+l) (by omega)]
  exact (le_add_of_nonneg_right (by unfold term; positivity)).trans h

def seed (v ξ : ℂ) (j : ℕ) := v*(ξ-1)^j

lemma emit_exact (v ξ : ℂ) (t j : ℕ) :
    emission (seed v ξ) t j = seed v ξ j * ξ^t := by
  induction t generalizing j with
  | zero => simp [emission]
  | succ t ih => rw [emission,ih,ih]; unfold seed; rw [pow_succ,pow_succ]; ring

def clip (d : ℕ) (x : ℕ → ℂ) (j : ℕ) := if j < d then x j else 0

lemma omitted (v ξ : ℂ) (hv : ‖v‖ ≤ 1) {t d : ℕ} (hd : 0 < d)
    {u w : ℝ} (hu : 0 ≤ u) (hw : ‖ξ-1‖ ≤ w) (ht : t*w ≤ 1)
    (cut : t < d ∨ 3*(t*w)^d / (d.factorial:ℝ) ≤ u) :
    ‖emission (clip d (seed v ξ)) t 0 - v*ξ^t‖ ≤ u := by
  have hw' := (norm_nonneg _).trans hw
  have eq : emission (seed v ξ) t 0 = v*ξ^t := by simp [emit_exact,seed]
  rw [← eq,binomial,binomial,← sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  have first (i : ℕ) (hi : i < d) :
      (t.choose i:ℂ) * clip d (seed v ξ) (0+i) - t.choose i * seed v ξ (0+i) = 0 :=
    by simp [clip,hi]
  by_cases short : t < d
  · exact (sum_eq_zero (fun i hi => by rw [first i (by have := mem_range.mp hi; omega),norm_zero])).le.trans hu
  rw [show t+1 = d+(t+1-d) by omega,sum_range_add]
  rw [sum_eq_zero (fun i hi => by rw [first i (mem_range.mp hi),norm_zero]),zero_add]
  refine le_trans (b:=∑ i ∈ range (t+1-d), term t w (d+i)) ?_ ?_
  · apply sum_le_sum
    intro i _
    simp only [zero_add,clip,show ¬d+i < d by omega,ite_false,mul_zero,zero_sub,norm_neg,
      norm_mul,Complex.norm_natCast,seed,norm_pow,term]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (by positivity) hv).trans
      (pow_le_pow_left₀ (norm_nonneg _) hw _)) (by positivity)
  refine (tail hw' ht hd _).trans (le_trans ?_ (cut.resolve_left short))
  have b := mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div (α:=ℝ) d t)
    (pow_nonneg hw' d)
  rw [div_mul_eq_mul_div,← mul_pow] at b
  unfold term
  rw [mul_div_assoc]
  linarith [show 0 ≤ (t.choose d:ℝ)*w^d by positivity]

theorem chunk {s L d t : ℕ} {u e : ℝ} (hs : 0 < s) (hl : 8*(L-1) ≤ s) (ht : t < L)
    (hd : 0 < d) (hu : 0 ≤ u) (he : 0 ≤ e)
    (cut : d = L ∨ 3*(7*((L-1:ℕ):ℝ)/s)^d / (d.factorial:ℝ) ≤ u)
    (grid : (∑ i ∈ range d, ((L-1).choose i:ℝ)*e) ≤ u)
    (v : ℂ) (hv : ‖v‖ ≤ 1) (x : ℕ → ℂ)
    (error : ∀ j, ‖x j - clip d (seed v (turn s)) j‖ ≤ if j < d then e else 0) :
    ‖emission x t 0 - v*(turn s)^t‖ ≤ 2*u := by
  have hi : (t:ℝ)*(7/s) ≤ 7*((L-1:ℕ):ℝ)/s := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by
      have h : (t:ℝ) ≤ ((L-1:ℕ):ℝ) := by exact_mod_cast (show t ≤ L-1 by omega)
      linarith) (by positivity)
  have step : (t:ℝ)*(7/s) ≤ 1 := by
    refine hi.trans (div_le_one_of_le₀ ?_ (by positivity))
    exact_mod_cast (by omega : 7*(L-1) ≤ s)
  have a := omitted v (turn s) hv hd hu (turn_size hs) step (by
    rcases cut with rfl|h
    · exact Or.inl ht
    · right; refine le_trans ?_ h; gcongr)
  have b := seed_mass x _ d t e error
  have le : ‖emission x t 0 - emission (clip d (seed v (turn s))) t 0‖ ≤ u := by
    refine b.trans (le_trans ?_ grid)
    rw [← sum_filter_of_ne (p:=fun i => i < d) (by
      intro i _ ne; by_contra h; simp [h] at ne)]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show ((range (t+1)).filter fun i => i < d) ⊆ range d from
        fun i hi => mem_range.mpr (mem_filter.mp hi).2) (fun _ _ _ => by positivity))
    exact sum_le_sum fun i hi => by
      simp only [(mem_filter.mp hi).2,ite_true]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose i (by omega))) he
  refine (norm_sub_le_norm_sub_add_norm_sub _ (emission (clip d (seed v (turn s))) t 0) _).trans ?_
  linarith

end CertifiedRoots.AllRoots.Orbit
