import CertifiedRoots.Envelope
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Coefficientwise differentiation and continuity of a product. These
lemmas also apply to complementary products and colliding factors. -/
noncomputable section
namespace CertifiedRoots.AllRoots
open Polynomial Finset FastStage2

variable {n : ℕ} {α : Type*} [TopologicalSpace α]

theorem continuous_factors (a : ℂ) (s : Finset (Fin n)) (z : α → Fin n → ℂ)
    (hz : ∀ i, Continuous (fun t => z t i)) (j : ℕ) :
    Continuous (fun t => (C a * ∏ i ∈ s, (X - C (z t i))).coeff j) := by
  induction s using Finset.induction_on generalizing j with
  | empty => simp; exact continuous_const
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    have eq (t) : C a * ((X-C (z t i)) * ∏ k ∈ s, (X-C (z t k))) =
        (X-C (z t i)) * (C a * ∏ k ∈ s, (X-C (z t k))) := mul_left_comm ..
    simp_rw [eq]
    simp only [sub_mul,coeff_sub,coeff_C_mul]
    simp only [coeff_C_mul] at ih
    refine Continuous.sub ?_ ((hz i).mul (ih j))
    cases j with
    | zero => simp; exact continuous_const
    | succ k => simp only [coeff_X_mul,coeff_C_mul]; exact ih k

theorem factor_mul_deriv {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {p q : 𝕜 → ℂ[X]} {u v : ℂ[X]} {t : 𝕜}
    (h : ∀ j, HasDerivAt (fun x => (p x).coeff j) (u.coeff j) t)
    (g : ∀ j, HasDerivAt (fun x => (q x).coeff j) (v.coeff j) t) (j : ℕ) :
    HasDerivAt (fun x => (p x * q x).coeff j) ((u * q t + p t * v).coeff j) t := by
  simp only [coeff_add,coeff_mul,← sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (h k.1).fun_mul (g k.2)

theorem factor_prod_deriv {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (p : ι → 𝕜 → ℂ[X]) (v : ι → ℂ[X]) (t : 𝕜)
    (h : ∀ i j, HasDerivAt (fun x => (p i x).coeff j) ((v i).coeff j) t) (j : ℕ) :
    HasDerivAt (fun x => (∏ i ∈ s, p i x).coeff j)
      ((∑ i ∈ s, v i * ∏ k ∈ s.erase i, p k t).coeff j) t := by
  induction s using Finset.induction_on generalizing j with
  | empty => simpa using hasDerivAt_const t ((1 : ℂ[X]).coeff j)
  | @insert i s hi ih =>
    simp only [prod_insert hi,sum_insert hi,erase_insert hi]
    have eq : (∑ k ∈ s, v k * ∏ m ∈ (insert i s).erase k, p m t) =
        p i t * ∑ k ∈ s, v k * ∏ m ∈ s.erase k, p m t := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [erase_insert_of_ne (show i ≠ k by rintro rfl; contradiction),
        prod_insert (fun h => hi (mem_erase.mp h).2),mul_left_comm]
    rw [eq]
    exact factor_mul_deriv (q:=fun x => ∏ k ∈ s, p k x) (h i) ih j

theorem deriv_factors (a : ℂ) (z : ℝ → Fin n → ℂ) (v : Fin n → ℂ) (t : ℝ)
    (h : ∀ i, HasDerivAt (fun x => z x i) (v i) t) (j : ℕ) :
    HasDerivAt (fun x => (prodPoly a (z x)).coeff j)
      ((∑ i, C (-v i) * lagrangeQ a (z t) i).coeff j) t := by
  have step (i : Fin n) (k : ℕ) :
      HasDerivAt (fun x => (X-C (z x i)).coeff k) ((C (-v i)).coeff k) t := by
    simp only [coeff_sub,coeff_C]
    by_cases hk : k = 0
    · simp only [hk,ite_true]
      simpa only [zero_sub] using (hasDerivAt_const t ((X:ℂ[X]).coeff 0)).fun_sub (h i)
    · simp only [hk, ite_false]
      exact hasDerivAt_const _ _
  have full := factor_prod_deriv univ (fun i x => X-C (z x i)) (fun i => C (-v i)) t step j
  have eq : (∑ i, C (-v i) * lagrangeQ a (z t) i) =
      C a * (∑ i, C (-v i) * ∏ k ∈ univ.erase i, (X-C (z t k))) := by
    rw [mul_sum]
    exact sum_congr rfl (fun i _ => mul_left_comm ..)
  simp only [prodPoly,eq,coeff_C_mul]
  exact full.const_mul a

theorem continuous_velocity (a : ℂ) (z v : ℝ → Fin n → ℂ)
    (hz : ∀ i, Continuous (fun x => z x i)) (hv : ∀ i, Continuous (fun x => v x i)) (j : ℕ) :
    Continuous (fun t => (∑ i, C (-v t i) * lagrangeQ a (z t) i).coeff j) := by
  simp only [finsetSum_coeff,coeff_C_mul]
  exact continuous_finsetSum _ fun i _ => (hv i).neg.mul (continuous_factors a _ z hz j)

end CertifiedRoots.AllRoots
