import CertifiedRoots.DyadicRecovery.Charge
import CertifiedRoots.DyadicRecovery.Mass
import CertifiedRoots.DyadicRecovery.Exclusion
import Mathlib.Analysis.Polynomial.MahlerMeasure

/-! The apparent-degree charge in the cost proof. Mahler measure
implements reflection of the interior factors. The sum retains
multiplicities even when the shifted row has a multiple root. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Work
open Polynomial Finset DyadicRecovery

def potential (p : ℂ[X]) (c : ℂ) (R : ℝ) :=
  (p.roots.map fun z => Charge.weight R (dist c z)).sum

def shift (p : ℂ[X]) (c : ℂ) (R : ℝ) (b : ℂ) :=
  C b * p.comp (C c + C (R:ℂ)*X)

lemma shift_degree (p : ℂ[X]) (c : ℂ) (R : ℝ) (b : ℂ) :
    (shift p c R b).natDegree ≤ p.natDegree := by
  apply (natDegree_C_mul_le ..).trans
  rw [natDegree_comp]
  have h : (C c + C (R:ℂ)*X).natDegree ≤ 1 :=
    (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_C_mul_le ..).trans (by simp)))
  exact (Nat.mul_le_mul_left _ h).trans (by simp)

private lemma local_factor (z c : ℂ) {R : ℝ} (hr : 0 < R) :
    128+‖(z-c)/(R:ℂ)‖ ≤ max 1 ‖(z-c)/(R:ℂ)‖ *
      Real.exp (128*Charge.weight R (dist c z)) := by
  let x := dist c z
  have ex : ‖(z-c)/(R:ℂ)‖ = x/R := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,norm_sub_rev]
    rw [show x = ‖c-z‖ from dist_eq_norm ..]
  have prod : max 1 (x/R) * Charge.weight R x = 1 := by
    rw [Charge.weight]; split
    · rename_i zero; simp [zero]
    next nz =>
      have hx : 0 < x := lt_of_le_of_ne dist_nonneg (Ne.symm nz)
      rcases le_total x R with h|h
      · rw [max_eq_left ((div_le_one hr).mpr h),min_eq_left ((one_le_div hx).mpr h),one_mul]
      · rw [max_eq_right ((one_le_div hr).mpr h),min_eq_right ((div_le_one hx).mpr h)]
        field_simp
  rw [ex]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
    (zero_le_one.trans (le_max_left ..)))
  change _ ≤ max 1 (x/R)*(128*Charge.weight R x+1)
  linarith [le_max_right (1:ℝ) (x/R)]

theorem mass_potential {d : ℕ} (p : ℂ[X]) (hp : p.natDegree ≤ d) (c : ℂ)
    {R : ℝ} (hr : 0 < R) (b : ℂ) :
    mass d 128 (shift p c R b) ≤
      (shift p c R b).mahlerMeasure * Real.exp (128*potential p c R) := by
  have constant (p : ℂ[X]) (hc : p.natDegree = 0) (b : ℂ) (d : ℕ) :
      mass d 128 (shift p c R b) ≤
        (shift p c R b).mahlerMeasure * Real.exp (128*potential p c R) := by
    rw [eq_C_of_natDegree_eq_zero hc]
    simp only [shift,C_comp,← map_mul,mahlerMeasure_const,potential,roots_C,
      Multiset.map_zero,Multiset.sum_zero,mul_zero,Real.exp_zero,mul_one]
    rw [mass,sum_eq_single_of_mem 0 (by simp)]
    · simp
    · intro i _ hi; simp [coeff_C,hi]
  induction d generalizing p b with
  | zero => exact constant p (by omega) b _
  | succ d ih =>
    by_cases hc : p.natDegree = 0
    · exact constant p hc b _
    have hn : p ≠ 0 := by rintro rfl; simp at hc
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root p (fun h => hc (by simp [natDegree,h]))
    obtain ⟨q,eq⟩ := dvd_iff_isRoot.mpr hz
    have hq : q ≠ 0 := by rintro rfl; simp [eq] at hn
    have hd : q.natDegree ≤ d := by
      rw [eq,natDegree_mul (X_sub_C_ne_zero _) hq,natDegree_X_sub_C] at hp; omega
    let w := (z-c)/(R:ℂ)
    let Q := shift q c R (b*R)
    have prod : shift p c R b = (X-C w)*Q := by
      unfold Q shift
      rw [eq,mul_comp,sub_comp,X_comp,C_comp,map_mul]
      have step : C w * C (R:ℂ) = C z-C c := by
        rw [← map_mul,show w*(R:ℂ) = z-c from div_mul_cancel₀ _ (by exact_mod_cast hr.ne'),map_sub]
      linear_combination C b * q.comp (C c + C (R:ℂ)*X) * step
    have pot : potential p c R = Charge.weight R (dist c z) + potential q c R := by
      unfold potential
      rw [eq,roots_mul (eq ▸ hn),roots_X_sub_C]
      simp
    rw [prod,pot,mahlerMeasure_mul,mahlerMeasure_X_sub_C,mul_add 128,Real.exp_add]
    have bound := ih q hd (b*R)
    refine (mass_factor Q w ((shift_degree ..).trans hd) (by norm_num : (0:ℝ) ≤ 128)).trans ?_
    exact (mul_le_mul (local_factor z c hr) bound (mass_nonneg _ (by norm_num) _)
      (mul_nonneg (zero_le_one.trans (le_max_left ..)) (Real.exp_pos _).le)).trans_eq (by
        unfold Q w; ring)

lemma unit_mass {d : ℕ} (p : ℂ[X]) (hp : p.natDegree ≤ d) :
    p.mahlerMeasure ≤ DyadicRecovery.weight p.coeff d := by
  have h := p.mahlerMeasure_le_sum_norm_coeff
  rw [sum_over_range _ (fun _ => norm_zero)] at h
  apply h.trans
  refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hp))
    (fun _ _ _ => norm_nonneg _)) ?_
  exact sum_le_sum fun i _ => Complex.norm_le_abs_re_add_abs_im _

end CertifiedRoots.AllRoots.Work
