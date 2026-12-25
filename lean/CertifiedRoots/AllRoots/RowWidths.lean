import CertifiedRoots.AllRoots.Widths

/-! Uniform bit budget for the stored integer data of every visited
square, before and after clipping. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Grid
open Polynomial Finset DyadicRecovery DyadicRecovery.Plan DyadicRecovery.Shift Traversal IntegerProduct
variable {d g i n k u f : ℕ} {a : Input} {c : ℂ} {V p : ℂ[X]} {sel : Bool} {r : Row}

lemma weight_min (sel : Bool) (i : ℕ) : 1 ≤ Grid.weight sel i := by
  cases sel
  · exact one_le_pow₀ (by norm_num : (1:ℝ) ≤ 32)
  · simp only [Grid.weight,ite_true,Shift.slope]
    split
    · exact le_rfl
    rename_i hi
    rw [le_div_iff₀ (by norm_num),one_mul]
    exact (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 32) hi).trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hi)))

def totalWeight (d : ℕ) (sel : Bool) (p : ℂ[X]) := Shift.mass (Grid.weight sel) d p.coeff

lemma project_le (p : ℂ[X]) (hp : p.natDegree ≤ d) (sel : Bool) :
    circle d 1 (view sel p).coeff ≤ totalWeight d sel p := by
  have first := circle_mono (d:=d) (view sel p).coeff
    (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) ≤ 32)
  cases sel
  · exact first
  · exact first.trans ((le_add_of_nonneg_left
      (components_nonneg (p.coeff 0))).trans_eq (slope_mass p d hp).symm)

lemma term_le (hi : i ≤ d) (sel : Bool) (p : ℂ[X]) :
    components (p.coeff i) ≤ totalWeight d sel p := by
  refine (le_mul_of_one_le_right (components_nonneg _) (weight_min sel i)).trans ?_
  exact single_le_sum (f:=fun j => components (p.coeff j)*Grid.weight sel j)
    (fun _ _ => mul_nonneg (components_nonneg _) (Grid.weight_nonneg _ _))
    (mem_range.mpr (Nat.lt_succ_of_le hi))

lemma plus_error (p q : ℂ[X]) (d : ℕ) (sel : Bool) :
    totalWeight d sel q ≤ totalWeight d sel p + dist sel d q p := by
  unfold totalWeight dist Shift.mass
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [←add_mul]
  have h := components_add (p.coeff i) (q.coeff i-p.coeff i)
  rw [add_sub_cancel] at h
  exact mul_le_mul_of_nonneg_right h (Grid.weight_nonneg _ _)

lemma chart_growth (H : Chart a g V) :
    circle (a.degree g) 8192 V.coeff ≤ 2^(a.C g+13*a.degree g+1) := by
  rw [pow_succ,pow_add,pow_mul,show (2:ℝ)^13 = 8192 by norm_num]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right H.mass (by positivity)) (by norm_num))
  unfold circle Shift.mass DyadicRecovery.mass
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [one_pow,mul_one,mul_right_comm _ ((8192:ℝ)^_)]
  exact mul_le_mul (by linarith [components_bound (V.coeff i),norm_nonneg (V.coeff i)])
    (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ (mem_range.mp hi))) (by positivity)
    (by positivity)

set_option maxRecDepth 4096
lemma target_growth (H : Chart a g V) (hv : a.Valid g) (hc : components c ≤ 2)
    (sel : Bool) (n : ℕ) :
    totalWeight (a.degree g) sel (target V (fullBits a g) n c) ≤ 2^(1600*a.L) := by
  have high := (DyadicRecovery.Shift.move V.coeff (a.degree g)
    (show (0:ℝ) ≤ 128*side n by have := side_pos n; positivity)
    (by norm_num : (0:ℝ) ≤ 32)
    (show 128*side n*32+components c ≤ 8192 by linarith [side_le n])).trans (chart_growth H)
  have d : (a.degree g:ℝ)+1 ≤ 2^a.degree g := by
    exact_mod_cast Nat.lt_two_pow_self (n:=a.degree g)
  have B : 0 < (2:ℝ)^fullBits a g := by positivity
  refine le_trans (b:= (2:ℝ)^fullBits a g * 2^a.degree g *
    circle (a.degree g) 32 (jet V.coeff (a.degree g) c (128*side n))) ?_ ?_
  · unfold totalWeight circle Shift.mass
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [target,coeff_C_mul,jet_coeff H.degree _ _ hi',
      show (2:ℂ)^fullBits a g = ↑((2:ℝ)^fullBits a g) by push_cast; rfl,positive_scale B.le]
    refine (mul_le_mul_of_nonneg_left ((weight_le sel hi').trans
      (mul_le_mul_of_nonneg_right d (by positivity))) (mul_nonneg B.le (components_nonneg _))).trans ?_
    exact le_of_eq (by ring)
  · refine (mul_le_mul_of_nonneg_left high (by positivity)).trans ?_
    rw [←pow_add,←pow_add]
    have cap := Work.cap_le hv
    unfold Work.cap at cap
    have := hv.short
    have := a.length_bound
    exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma Row.Valid.bounded (H : r.Valid sel (target V (fullBits a g) n c)
    (a.degree g) (localUnit a g) n k u f) (hv : a.Valid g)
    (chart : Chart a g V) (hc : components c ≤ 2) (hn : n ≤ extent a g) :
    Bounded r.deg (1600*a.L+2) r.poly.coeff ∧ r.err ≤ 2^(1600*a.L+1) := by
  have low := target_growth chart hv hc sel n
  have bound := (project_le _ H.degree sel).trans low
  have xi : (threshold a g:ℝ) ≤ 2^(1600*a.L) := by
    rw [threshold,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (by have := precision_le hv; omega)
  have he : (r.err:ℝ) ≤ 2^(1600*a.L+1) := by
    rw [pow_succ]
    linarith only [xi,bound,H.reserve hn,Nat.cast_nonneg (α:=ℝ) r.err]
  refine ⟨?_,by exact_mod_cast he⟩
  intro i hi
  refine (term_le (hi.trans H.cap) sel _).trans
    ((plus_error _ _ _ _).trans ((add_le_add low (H.close.trans he)).trans ?_))
  rw [pow_succ (2:ℝ) (1600*a.L+1)]
  simp only [pow_succ (2:ℝ) (1600*a.L)]
  linarith [show 0 ≤ (2:ℝ)^(1600*a.L) by positivity]

end CertifiedRoots.AllRoots.Grid
