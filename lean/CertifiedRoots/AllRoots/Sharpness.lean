import CertifiedRoots.AllRoots.Rudin
import CertifiedRoots.AllRoots.FactorCalculus
import Mathlib.Analysis.Complex.Liouville
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-! Sharpness for independent relative disks. Only the roots of unity
move. The other factor can have roots at any of the same locations. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Sharpness
open Finset Polynomial
variable {m : ℕ} {A B : ℂ[X]} {ω z : ℂ}

lemma quotient (hm : 0 < m) (ha : Signs m A) (hz : z^m = 1)
    (h : (X-C z)*B = (X^m-1)*A) : B.coeff (m-1) = A.eval z := by
  have step (j : ℕ) (hj : j < m) :
      ((X-C z)*B).coeff j = -A.coeff j := by
    rw [h,sub_mul,one_mul,coeff_sub,coeff_X_pow_mul',ite_eq_right (not_le.mpr hj),zero_sub]
  have recu (k : ℕ) (hk : k < m) :
      ∑ j ∈ range (k+1), A.coeff j * z^j = B.coeff k * z^(k+1) := by
    induction k with
    | zero =>
      have e := step 0 hm
      rw [sub_mul,coeff_sub,coeff_X_mul_zero,coeff_C_mul,zero_sub,neg_inj] at e
      simp [←e,mul_comm]
    | succ k ih =>
      have e := step (k+1) hk
      rw [sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul] at e
      rw [sum_range_succ,ih (by omega),show A.coeff (k+1) = z*B.coeff (k+1) - B.coeff k by
        linear_combination e,pow_succ z (k+1)]
      ring
  have endpt := recu (m-1) (by omega)
  rw [Nat.sub_add_cancel hm,hz,mul_one] at endpt
  rw [eval_eq_sum_range' (show A.natDegree < m by rw [ha.degree hm]; omega),endpt]

lemma split (hm : 0 < m) (hω : IsPrimitiveRoot ω m) :
    ∏ i ∈ range m, (X-C (ω^i)) = X^m-1 := by
  simpa using (X_pow_sub_C_eq_prod hω hm (one_pow m)).symm

def moved (m : ℕ) (A : ℂ[X]) (ω : ℂ) (d : ℕ → ℂ) :=
  (∏ i ∈ range m, (X-C (ω^i*(1+d i)))) * A

def error (m : ℕ) (A : ℂ[X]) (ω : ℂ) (u : ℕ → ℂ) (w : ℂ) :=
  (moved m A ω (fun i => w*u i) - (X^m-1)*A).coeff (m-1)

lemma diff (m : ℕ) (A : ℂ[X]) (ω : ℂ) (u : ℕ → ℂ) (t : ℂ) :
    HasDerivAt (error m A ω u)
      (∑ i ∈ range m, -(ω^i*u i) *
        ((∏ k ∈ (range m).erase i, (X-C (ω^k*(1+t*u k)))) * A).coeff (m-1)) t := by
  let f := fun (i : ℕ) (x : ℂ) => X-C (ω^i*(1+x*u i))
  have h (i j : ℕ) : HasDerivAt (fun x => (f i x).coeff j) ((C (-(ω^i*u i))).coeff j) t := by
    simp only [f,coeff_sub,coeff_C]
    by_cases e : j = 0
    · simp only [ite_eq_left e]
      simpa only [one_mul,zero_sub] using (hasDerivAt_const t ((X:ℂ[X]).coeff j)).fun_sub
        ((((hasDerivAt_id' t).mul_const (u i)).const_add 1).const_mul (ω^i))
    · simp only [ite_eq_right e]
      exact hasDerivAt_const _ _
  have g (j : ℕ) : HasDerivAt (fun _ : ℂ => A.coeff j) ((0:ℂ[X]).coeff j) t := by
    rw [coeff_zero]; exact hasDerivAt_const _ _
  have d := factor_mul_deriv (q:=fun _ => A)
    (factor_prod_deriv (range m) f (fun i => C (-(ω^i*u i))) t h) g (m-1)
  unfold error
  simpa only [moved,f,coeff_sub,mul_zero,add_zero,sum_mul,mul_assoc,
    finsetSum_coeff,coeff_C_mul] using d.sub_const (((X^m-1)*A).coeff (m-1))

lemma phase (a : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ u*a = (‖a‖:ℂ) := by
  by_cases e : a = 0
  · exact ⟨1,norm_one,by simp [e]⟩
  exact ⟨(‖a‖:ℂ)/a,by simp [div_self (norm_ne_zero_iff.mpr e)],div_mul_cancel₀ _ e⟩

lemma aligned (hm : 0 < m) (ha : Signs m A) (hω : IsPrimitiveRoot ω m) :
    ∃ u : ℕ → ℂ, (∀ i, ‖u i‖ = 1) ∧
      ‖deriv (error m A ω u) 0‖ = ∑ i ∈ range m, ‖A.eval (ω^i)‖ := by
  choose u hu eq using fun i : ℕ => phase (-(ω^i)*A.eval (ω^i))
  refine ⟨u,hu,?_⟩
  rw [(diff m A ω u 0).deriv]
  simp only [zero_mul,add_zero,mul_one]
  have term (i : ℕ) (hi : i ∈ range m) :
      -(ω^i*u i) * ((∏ k ∈ (range m).erase i, (X-C (ω^k))) * A).coeff (m-1) =
        (‖A.eval (ω^i)‖:ℂ) := by
    have hz : (ω^i)^m = 1 := by rw [←pow_mul,mul_comm,pow_mul,hω.pow_eq_one,one_pow]
    have fact : (X-C (ω^i))*((∏ k ∈ (range m).erase i, (X-C (ω^k))) * A) = (X^m-1)*A := by
      rw [←mul_assoc,mul_prod_erase _ (fun k => X-C (ω^k)) hi,split hm hω]
    rw [quotient hm ha hz fact,neg_mul_eq_neg_mul, mul_comm _ (u i),mul_assoc,eq i,
      norm_mul,norm_neg,norm_pow,hω.norm'_eq_one hm.ne',one_pow,one_mul]
  rw [sum_congr rfl term,←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]

lemma circle {f : ℂ → ℂ} (hf : Differentiable ℂ f) {η : ℝ} (hη : 0 < η) :
    ∃ w : ℂ, ‖w‖ = η ∧ η*‖deriv f 0‖ ≤ ‖f w‖ := by
  obtain ⟨w,hw,hmax⟩ := (isCompact_sphere (0:ℂ) η).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr hη.le) hf.continuous.norm.continuousOn
  refine ⟨w,by simpa [Metric.mem_sphere] using hw,?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ hη).mp (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hη
    hf.diffContOnCl fun z hz => hmax hz)

/-- At every power-of-two length m and every positive radius, some
independent displacements of modulus η attain at least η m² / √(2m)
in a single coefficient of a degree 2m−1 input with peak one. -/
theorem independent (d : ℕ) {η : ℝ} (hη : 0 < η) :
    let m := 2^d
    ∃ (A : ℂ[X]) (ω : ℂ) (v : ℕ → ℂ), IsPrimitiveRoot ω m ∧
      (∀ i, ‖v i‖ = η) ∧ ((X^m-1)*A).natDegree = 2*m-1 ∧
      Tropical.peak (2*m-1) ((X^m-1)*A) 1 = 1 ∧
      η*((m:ℝ)^2 / Real.sqrt (2*m)) ≤ ‖(moved m A ω v - (X^m-1)*A).coeff (m-1)‖ := by
  let m : ℕ := 2^d
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨A,B,ha,_,h⟩ := rudin d
  let ω := Complex.exp (2*Real.pi*Complex.I/m)
  have hω : IsPrimitiveRoot ω m := Complex.isPrimitiveRoot_exp m hm.ne'
  obtain ⟨u,hu,eq⟩ := aligned hm ha hω
  obtain ⟨w,hw,le⟩ := circle (f:=error m A ω u)
    (fun t => (diff m A ω u t).differentiableAt) hη
  refine ⟨A,_,fun i => w*u i,hω,fun i => by rw [norm_mul,hu,hw,mul_one],
    (input ha).degree (by omega),peak hm ha,?_⟩
  rw [eq] at le
  exact le_trans (mul_le_mul_of_nonneg_left (moment hm ha hω fun z hz =>
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) (h z hz).le) hη.le) le

end CertifiedRoots.AllRoots.Sharpness
