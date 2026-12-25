import CertifiedRoots.AllRoots.Translate

/-! Tail bound for a full translation at the planned retained length.
The estimate uses only the chart mass and the location of the center. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Grid
open Polynomial Finset DyadicRecovery DyadicRecovery.Shift DyadicRecovery.Screen Traversal
open DyadicRecovery.Plan

variable {a : Input} {g n i d C₀ B : ℕ} {V : ℂ[X]} {c : ℂ}

def target (V : ℂ[X]) (B n : ℕ) (c : ℂ) :=
  C ((2:ℂ)^B) * shifted V c (128*side n)

lemma target_degree (hp : V.natDegree ≤ d) (B n : ℕ) (c : ℂ) :
    (target V B n c).natDegree ≤ d :=
  (natDegree_C_mul_le ..).trans (shifted_degree hp ..)

lemma target_shift (V : ℂ[X]) (B n j : ℕ) (c x : ℂ) :
    shifted (target V B n c) x (side j) =
      target V B (n+j) (c + (↑(128*side n : ℝ):ℂ)*x) := by
  apply Polynomial.funext
  intro z
  simp only [target,shifted,eval_comp,eval_mul,eval_C,eval_add,eval_X,side_add,Complex.ofReal_mul]
  congr 2
  ring

private lemma center_bound (hm : DyadicRecovery.mass d 1 V ≤ 2^C₀) (hc : components c ≤ 2)
    (hi : i ≤ d) : components (jet V.coeff d c 1 i) ≤ 2^(C₀+2*d+1) := by
  have low : components (jet V.coeff d c 1 i) ≤ circle d 1 (jet V.coeff d c 1) := by
    have t := single_le_sum (s:=range (d+1)) (f:=fun j => components (jet V.coeff d c 1 j))
      (fun _ _ => components_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hi))
    simpa [circle,DyadicRecovery.Shift.mass] using t
  refine low.trans ((DyadicRecovery.Shift.move _ _ (by norm_num) (by norm_num)
    (show (1:ℝ)*1+components c ≤ 3 by linarith)).trans ?_)
  rw [pow_succ,pow_add,pow_mul,show (2:ℝ)^2 = 4 by norm_num]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (by positivity)) (by norm_num))
  unfold circle DyadicRecovery.Shift.mass DyadicRecovery.mass
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [one_pow,mul_one]
  have bigger : (3:ℝ)^j ≤ 4^d := by
    have := mem_range.mp hj
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (3:ℝ) ≤ 4) j).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  refine (mul_le_mul_of_nonneg_left bigger (components_nonneg _)).trans ?_
  rw [mul_right_comm _ ((4:ℝ)^d)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith [components_bound (V.coeff j), norm_nonneg (V.coeff j)]

lemma target_tail (hp : V.natDegree ≤ d) (hm : DyadicRecovery.mass d 1 V ≤ 2^C₀)
    (hc : components c ≤ 2) (hi : i ≤ d) (pay : B+C₀+2*d+1+12*i ≤ n*i) :
    components ((target V B n c).coeff i)*32^i ≤ 1 := by
  have he : (target V B n c).coeff i =
      (↑((2:ℝ)^B*(128*side n)^i):ℂ)*jet V.coeff d c 1 i := by
    rw [target,coeff_C_mul,jet_coeff hp _ _ hi,jet_scale]
    push_cast
    ring
  rw [he,positive_scale (by have := side_pos n; positivity)]
  have h := center_bound hm hc hi
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (by have := side_pos n; positivity)) (by positivity)).trans ?_
  have high : (2:ℝ)^B * 2^(C₀+2*d+1) * ((128:ℝ)*32)^i ≤ ((2:ℝ)^n)^i := by
    rw [show (128:ℝ)*32 = 2^12 by norm_num,←pow_mul,←pow_mul,←pow_add,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [side,mul_one_div,div_pow]
  field_simp
  rw [mul_pow] at high
  linarith only [high]

lemma len_bounds (a : Input) (g n : ℕ) :
    1 ≤ Work.len a g n ∧ Work.len a g n ≤ a.degree g+1 := by
  unfold Work.len
  have : 0 ≤ Work.cap a g / (n-12) := Nat.zero_le _
  split <;> omega

lemma planned_tail (hp : V.natDegree ≤ a.degree g) (hm : DyadicRecovery.mass (a.degree g) 1 V ≤ 2^a.C g)
    (hc : components c ≤ 2) (n : ℕ) :
    Tail (target V (fullBits a g) n c) (a.degree g) (Work.len a g n-1) := by
  intro i hi drop
  refine target_tail hp hm hc hi ?_
  unfold Work.len at drop
  split at drop
  · omega
  rename_i hn
  have h : Work.cap a g / (n-12) < i := by omega
  have j := (Nat.div_lt_iff_lt_mul (by omega : 0 < n-12)).mp h
  rw [Nat.mul_sub,Nat.mul_comm i n,Nat.mul_comm i 12] at j
  unfold Work.cap at j
  omega

end CertifiedRoots.AllRoots.Grid
