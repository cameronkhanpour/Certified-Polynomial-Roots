import CertifiedRoots.DyadicRecovery.Screen
import CertifiedRoots.DyadicRecovery.Convolution
import CertifiedRoots.DyadicRecovery.Plan

/-!
# At the final selection level a derivative row is small

Unlike the terminal count, this argument does not follow a known
root. A square need only pass the coarse geometric test. Even if
no previous test has succeeded, the variation test must succeed.
-/

namespace CertifiedRoots.DyadicRecovery.Screen

open Polynomial Finset
noncomputable section

variable {d k D C₀ E : ℕ} {V : ℂ[X]} {c : ℂ} {R : ℝ}

lemma derivative_mass (h : V.natDegree ≤ d) :
    mass d 1 (derivative V) ≤ d*mass d 1 V := by
  simp only [mass,one_pow,mul_one]
  rw [sum_range_succ, coeff_derivative, coeff_eq_zero_of_natDegree_lt
    (Nat.lt_succ_of_le h),zero_mul,norm_zero,add_zero,
    sum_range_succ' (f:=fun i => ‖V.coeff i‖),mul_add,mul_sum]
  refine le_add_of_le_of_nonneg (sum_le_sum ?_) (by positivity)
  intro j hj
  rw [coeff_derivative,norm_mul,← Nat.cast_succ,Complex.norm_natCast,mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt (mem_range.mp hj))) (norm_nonneg _)

lemma shifted_mass (h : V.natDegree ≤ d) (hr : 0 < R) (hw : ‖c‖ ≤ 1+R)
    (hd : (d:ℝ)*(2*R) ≤ 1/2) :
    mass d (1/64) (shifted V c R) ≤ 2 * mass d 1 V := by
  have hv : shifted V c R = model (jet V.coeff d c R) d := by
    rw [model_jet]
    have hf : model V.coeff d = V := by
      apply Polynomial.funext
      intro z
      rw [eval_model,eval_eq_sum_range' (Nat.lt_succ_of_le h)]
    rw [hf]
    rfl
  let term (j i : ℕ) := ‖V.coeff i‖ * (R^j * ‖c‖^(i-j) * (i.choose j:ℝ))
  rw [hv,mass,mass]
  calc
    _ ≤ ∑ j ∈ range (d+1), ∑ i ∈ range (d+1), term j i := by
      refine sum_le_sum fun j hj => ?_
      rw [Graeffe.model_coeff _ hj]
      refine (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (by norm_num) (by norm_num))).trans ?_
      unfold jet
      refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
      simp only [term,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hr,le_refl]
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hid : i ≤ d := Nat.le_of_lt_succ (mem_range.mp hi)
      unfold term
      rw [← mul_sum,padded_binomial R ‖c‖ hid,one_pow,mul_one,mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left (enlarged_mass hid hr hd hw) (norm_nonneg _)

lemma shifted_derivative_mass (h : V.natDegree ≤ d) (hr : 0 < R) (hw : ‖c‖ ≤ 1+R)
    (hd : (d:ℝ)*(2*R) ≤ 1/2) :
    mass d (1/64) (derivative (shifted V c R)) ≤ R*(2*(d*mass d 1 V)) := by
  have he : derivative (shifted V c R) = Polynomial.C (R:ℂ) * shifted (derivative V) c R := by
    rw [shifted,derivative_comp,shifted]
    simp
  have hd' : (derivative V).natDegree ≤ d :=
    (natDegree_derivative_le V).trans (by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((shifted_mass hd' hr hw hd).trans
      (mul_le_mul_of_nonneg_left (derivative_mass h) (by norm_num))) hr.le)
  rw [he,mass,mass,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [coeff_C_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,mul_assoc]

lemma final_radius (hD : E+C₀+d.size+12 ≤ D) (hr : R = 128/(2:ℝ)^D) :
    R*d*(2:ℝ)^C₀ ≤ 1/(32*2^E) := by
  have hd : (d:ℝ) ≤ 2^d.size := by exact_mod_cast (Nat.lt_size_self d).le
  have h₁ : (2:ℝ)^(E+C₀+d.size+12) ≤ 2^D :=
    pow_le_pow_right₀ (by norm_num) hD
  rw [hr]
  calc
    _ ≤ 128/(2:ℝ)^(E+C₀+d.size+12)*2^d.size*2^C₀ := by gcongr
    _ = _ := by simp only [pow_add]; field_simp; ring

/-- The result is for the stored downward-rounded sum b. Budget e
includes all coefficient error for the derivative row. -/
theorem small_ending (h : V.natDegree ≤ d) (hw : ‖c‖ ≤ 1+R)
    (hD : E+C₀+d.size+12 ≤ D) (hr : R = 128/(2:ℝ)^D)
    (hm : mass d 1 V ≤ 2^C₀)
    {v : ℕ → ℂ} {b e a : ℝ}
    (hrow : Row (derivative (shifted V c R)) d v (1/64) b e a)
    (he : e ≤ 1/2^E/64) : b ≤ 2*(1/2^E) := by
  have hr' : 0 < R := by rw [hr]; positivity
  have hv := final_radius hD hr
  have hd : (d:ℝ)*(2*R) ≤ 1/2 := by
    have h₁ : 1 ≤ (2:ℝ)^C₀ := one_le_pow₀ (by norm_num)
    have h₂ : 1 ≤ (2:ℝ)^E := one_le_pow₀ (by norm_num)
    have h₃ : 1/(32*(2:ℝ)^E) ≤ 1/32 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith [le_mul_of_one_le_right (show 0 ≤ R*d by positivity) h₁]
  have ht := shifted_derivative_mass h hr' hw hd
  have ht' : R*(2*(d*mass d 1 V)) ≤ R*(2*(d*(2:ℝ)^C₀)) := by gcongr
  rw [show 1/(32*(2:ℝ)^E) = 1/2^E/32 by ring] at hv
  linarith [hrow.bounds.1, show 0 < 1/(2:ℝ)^E by positivity]

/-- Both endpoint step exponents fit the common depth when a chart
has a smaller degree than the planned maximum. -/
lemma planned_depth (a : Plan.Input) (g : ℕ) (hE : E ≤ a.high g) (hd : d ≤ a.degree g) :
    E + a.C g + d.size + 12 ≤ a.D g := by
  have hs : d.size ≤ (a.degree g).size :=
    Nat.size_le.mpr (hd.trans_lt (Nat.lt_size_self _))
  unfold Plan.Input.D
  omega

end
end CertifiedRoots.DyadicRecovery.Screen
