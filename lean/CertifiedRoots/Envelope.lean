import CertifiedRoots.Refinements
import Mathlib.LinearAlgebra.Lagrange

/-!
# A posteriori coefficient bounds for a complete root list

The statement below uses exact complex arithmetic. The upper bounds on
the Newton corrections, the row sums and the tilted masses are hypotheses.
It does not assume bounds on any coefficient of the output polynomial.
-/

namespace CertifiedRoots

open Polynomial FastStage2 TropicalStage1

lemma lagrange_degree_lt {n : ℕ} (hn : 0 < n)
    (an : ℂ) (r : Fin n → ℂ) (i : Fin n) : (lagrangeQ an r i).natDegree < n := by
  unfold lagrangeQ
  refine (natDegree_C_mul_le ..).trans_lt ((natDegree_prod_le ..).trans_lt ?_)
  simp [Finset.card_erase_of_mem]
  omega

/-- Exact interpolation in the basis given by the leave-one-out products. -/
lemma lagrange_expansion {n : ℕ} (hn : 0 < n) (an : ℂ) (han : an ≠ 0)
    (p : ℂ[X]) (r : Fin n → ℂ) (hdist : Function.Injective r)
    (hdeg : (p - prodPoly an r).degree < n) :
    ∃ w : Fin n → ℂ, p - prodPoly an r = ∑ i, C (w i) * lagrangeQ an r i := by
  let w := fun i => p.eval (r i) / (lagrangeQ an r i).eval (r i)
  refine ⟨w, Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hdist.injOn ?_ ?_ ?_⟩
  · simpa using hdeg
  · simp only [Finset.card_univ, Fintype.card_fin]
    refine (degree_sum_le ..).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 ?_)
    intro i _
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      ((natDegree_C_mul_le ..).trans_lt (lagrange_degree_lt hn an r i)))
  · intro i _
    rw [eval_sub, prodPoly_eq_mul_lagrangeQ an r i, eval_mul, eval_sub, eval_X, eval_C,
        sub_self, zero_mul, sub_zero, eval_finset_sum_poly, Finset.sum_eq_single i]
    · have hne : (lagrangeQ an r i).eval (r i) ≠ 0 := by
        simp only [lagrangeQ, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
        exact mul_ne_zero han (Finset.prod_ne_zero_iff.mpr fun j hj =>
          sub_ne_zero.mpr (hdist.ne (Finset.mem_erase.mp hj).1.symm))
      exact (by rw [eval_mul, eval_C]; exact (div_mul_cancel₀ _ hne).symm)
    · intro j _ hji
      simp only [lagrangeQ, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩) (sub_self _)]
      simp
    · simp

/-- Untilt the synthetic division bound. No lower bound on separation
from the unit circle is needed. -/
theorem envelope_division {n k peak : ℕ} (g : ℕ → ℝ)
    (hg : IsDiscreteConcave n g) (hk : k < n) (hp : peak ≤ n)
    (P Q : ℂ[X]) (z : ℂ) (hz : z ≠ 0) (A W : ℝ) (hA : 0 ≤ A)
    (hpoly : P = (X - C z) * Q) (hdeg : Q.coeff n = 0)
    (hsize : ∀ j ≤ n, ‖P.coeff j‖ ≤ A * Real.exp (g j))
    (hmass : ∑ j ∈ Finset.range (n+1), Real.exp (g j) * ‖z‖^j ≤
      W * (Real.exp (g peak) * ‖z‖^peak)) :
    ‖Q.coeff k‖ * ‖z‖ ≤ A * W * Real.exp (g k) := by
  let G := fun j : ℕ => g j + j * Real.log ‖z‖
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hG : IsDiscreteConcave n G := by
    intro j hj
    simp only [G, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    linarith [hg j hj]
  have hexp (j : ℕ) : Real.exp (G j) = Real.exp (g j) * ‖z‖^j := by
    unfold G
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hz']
  have hsize' (j : ℕ) (hj : j ≤ n) :
      ‖P.coeff j‖ * ‖z‖^j ≤ A * Real.exp (G j) := by
    rw [hexp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hsize j hj) (pow_nonneg hz'.le _)
  have hm : ∑ j ∈ Finset.range (n+1), Real.exp (G j) ≤ W * Real.exp (G peak) := by
    simp only [hexp]
    exact hmass
  apply le_of_mul_le_mul_right _ (show 0 < ‖z‖^k * Real.exp (G peak) by positivity)
  calc
    _ = ‖Q.coeff k‖ * ‖z‖^(k+1) * Real.exp (G peak) := by rw [pow_succ]; ring
    _ ≤ _ := tilted_division hG hk hp P Q z A hA hpoly hdeg hsize'
    _ ≤ A * (W * Real.exp (G peak)) * Real.exp (G k) := by gcongr
    _ = _ := by rw [hexp k]; ring

/-- **Positive envelope certificate.** The degree hypothesis means that
the degree and leading coefficient agree with the product polynomial.
Any index with a verified tilted mass bound can be used for each point.
No estimates on the coefficients of the product are assumed. -/
theorem positive_envelope {n : ℕ} (hn : 0 < n) (an : ℂ) (han : an ≠ 0)
    (p : ℂ[X]) (r : Fin n → ℂ) (hdist : Function.Injective r)
    (hr : ∀ i, r i ≠ 0) (hdeg : (p - prodPoly an r).degree < n)
    (g : ℕ → ℝ) (hg : IsDiscreteConcave n g)
    (ha : ∀ j ≤ n, ‖p.coeff j‖ ≤ Real.exp (g j))
    (v W : Fin n → ℝ) (ρ β : ℝ)
    (hdp : ∀ i, (derivative p).eval (r i) ≠ 0)
    (hu : ∀ i, ‖p.eval (r i) / (derivative p).eval (r i)‖ ≤ v i)
    (hρ : ∀ i, ∑ j ∈ Finset.univ.erase i, (v i + v j) / ‖r i - r j‖ ≤ ρ)
    (hlt : ρ < 1)
    (hmass : ∀ i, ∃ l ≤ n, ∑ j ∈ Finset.range (n+1), Real.exp (g j) * ‖r i‖^j ≤
      W i * (Real.exp (g l) * ‖r i‖^l))
    (hβ : ∑ i, (v i / (1-ρ)) * W i / ‖r i‖ ≤ β) (hb : β < 1) :
    ∀ j ≤ n, ‖(p - prodPoly an r).coeff j‖ / Real.exp (g j) ≤ β / (1-β) := by
  obtain ⟨w, he⟩ := lagrange_expansion hn an han p r hdist hdeg
  have hw := positive_from_interpolation hn an r hdist han p w v ρ he hdp hu hρ hlt
  let P := prodPoly an r
  let D := p - P
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.range (n+1))
    (fun j => ‖D.coeff j‖ / Real.exp (g j)) (Finset.nonempty_range_iff.mpr (by omega))
  let E := ‖D.coeff k‖ / Real.exp (g k)
  have hE : 0 ≤ E := div_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hsize (j : ℕ) (hj : j ≤ n) : ‖P.coeff j‖ ≤ (1+E) * Real.exp (g j) := by
    have hs : ‖D.coeff j‖ ≤ E * Real.exp (g j) := (div_le_iff₀ (Real.exp_pos _)).mp
      (hmax j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
    calc
      _ = ‖p.coeff j - D.coeff j‖ := by simp [D]
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith [ha j hj])
  simp only [Finset.mem_range] at hk
  have hcoeff (i : Fin n) :
      ‖(lagrangeQ an r i).coeff k‖ * ‖r i‖ ≤ (1+E) * W i * Real.exp (g k) := by
    obtain ⟨l, hl, hmass'⟩ := hmass i
    have hq := coeff_eq_zero_of_natDegree_lt (lagrange_degree_lt hn an r i)
    rcases (Nat.le_of_lt_succ hk).lt_or_eq with h | h
    · exact envelope_division g hg h hl P _ _ (hr i) _ _ (by linarith)
        (prodPoly_eq_mul_lagrangeQ an r i) hq hsize hmass'
    · have hri : 0 < ‖r i‖ := norm_pos_iff.mpr (hr i)
      have hw0 : 0 ≤ W i := by
        apply nonneg_of_mul_nonneg_left _ (by positivity :
          0 < Real.exp (g l) * ‖r i‖^l)
        exact le_trans (by positivity) hmass'
      rw [h, hq, norm_zero, zero_mul]
      positivity
  have hclose : E ≤ β * ((1+E) * Real.exp (g k)) / Real.exp (g k) := by
    apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
    change ‖(p - prodPoly an r).coeff k‖ ≤ _
    rw [he, finsetSum_coeff]
    refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hβ (by positivity)))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [coeff_C_mul, norm_mul]
    have hri : 0 < ‖r i‖ := norm_pos_iff.mpr (hr i)
    calc
      _ ≤ v i / (1-ρ) * (((1+E) * W i * Real.exp (g k)) / ‖r i‖) :=
        mul_le_mul (hw i) ((le_div_iff₀ hri).mpr (hcoeff i))
          (norm_nonneg _) ((norm_nonneg _).trans (hw i))
      _ = _ := by field_simp
  rw [← mul_assoc, mul_div_cancel_right₀ _ (Real.exp_pos _).ne'] at hclose
  intro j hj
  refine le_trans (hmax j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) ?_
  change E ≤ _
  rw [le_div_iff₀ (by linarith)]
  linarith

end CertifiedRoots
