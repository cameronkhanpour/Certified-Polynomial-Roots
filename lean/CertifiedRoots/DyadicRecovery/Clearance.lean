import CertifiedRoots.DyadicRecovery.Mass
import CertifiedRoots.DyadicRecovery.Exclusion

/-!
# The outer side of the Graeffe gap

Beyond sixteen disk radii, root squaring makes the constant
coefficient dominant in the last row. The argument below does not
assume a dominance margin. It requires a bound on accumulated error
and a lower bound on the renormalized constant.
-/

namespace CertifiedRoots.DyadicRecovery

open Finset Polynomial

lemma squared_clearance {R : ℝ} (hR : 0 ≤ R) (p q : ℂ[X])
    (h : ∀ z : ℂ, p.eval z = 0 → R ≤ ‖z‖)
    (hs : ∀ z : ℂ, q.eval (z^2) = p.eval z * p.eval (-z)) :
    ∀ w : ℂ, q.eval w = 0 → R^2 ≤ ‖w‖ := by
  intro w hw
  obtain ⟨z,rfl⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < 2)
  rw [hs, mul_eq_zero] at hw
  rw [norm_pow]
  apply pow_le_pow_left₀ hR _ _
  rcases hw with hp | hp
  · exact h _ hp
  · simpa using h _ hp

theorem after_squaring (p : ℕ → ℂ[X]) {d : ℕ} (hd : 1 ≤ d)
    (h : ∀ z : ℂ, (p 0).eval z = 0 → 16 ≤ ‖z‖)
    (hs : ∀ i < (d.size+4).size, ∀ z : ℂ,
      (p (i+1)).eval (z^2) = (p i).eval z * (p i).eval (-z)) :
    ∀ z : ℂ, (p (d.size+4).size).eval z = 0 → 32*(d:ℝ) ≤ ‖z‖ := by
  have hr : ∀ i ≤ (d.size+4).size, ∀ z : ℂ, (p i).eval z = 0 → 16^(2^i) ≤ ‖z‖ := by
    intro i hi
    induction i with
    | zero => simpa using h
    | succ i ih =>
      rw [pow_succ, pow_mul]
      exact squared_clearance (by positivity) (p i) _ (ih (by omega)) (hs i hi)
  intro z hz
  have hb := (graeffe_growth hd).1
  calc
    _ ≤ 32 * (2:ℝ)^d.size := by
      gcongr
      exact_mod_cast (Nat.lt_size_self d).le
    _ = (2:ℝ)^(d.size+5) := by rw [pow_add]; ring
    _ ≤ (16:ℝ)^(2^(d.size+4).size) := by
      exact (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hb).trans
        (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    _ ≤ _ := hr _ le_rfl z hz

theorem small_tail (p : ℂ[X]) {d : ℕ} (hp : p.natDegree ≤ d)
    (h : ∀ z : ℂ, p.eval z = 0 → 32*(d:ℝ) ≤ ‖z‖) :
    (∑ j ∈ (range (d+1)).erase 0, ‖p.coeff j‖) ≤ ‖p.coeff 0‖/31 := by
  let t : ℝ := 1/(1+32*d)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := by
    unfold t
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg (α := ℝ) d)]
  have hmul : t*(1+32*d) = 1 := by unfold t; field_simp
  have hscale : 1-(d:ℝ)*t ≤ (1-t)^d := by
    have ha := one_add_mul_le_pow (a := -t) (by linarith) d
    convert ha using 1; ring
  have hm := mass_bound p hp 0 (s := 1) (τ := 1-t) (by norm_num)
    (by linarith) (by linarith) (by
      intro z hz
      rw [zero_sub, norm_neg]
      linarith [mul_le_mul_of_nonneg_left (h z hz) ht])
  rw [← coeff_zero_eq_eval_zero] at hm
  have hb : 31/32 ≤ (1-t)^d := by linarith
  have hsum := (mul_le_mul_of_nonneg_right hb (mass_nonneg d (by norm_num : (0:ℝ) ≤ 1) p)).trans hm
  simp only [mass, one_pow, mul_one] at hsum
  rw [← Finset.sum_erase_add _ _ (show 0 ∈ range (d+1) by simp)] at hsum
  linarith

theorem final_exclusion (p : ℂ[X]) (v : ℕ → ℂ) {d : ℕ} {E : ℝ}
    (hp : p.natDegree ≤ d) (h : ∀ z : ℂ, p.eval z = 0 → 32*(d:ℝ) ≤ ‖z‖)
    (hc : 1/2 ≤ ‖p.coeff 0‖) (he : weight (fun j => v j - p.coeff j) d ≤ E)
    (hE : E ≤ 1/64) :
    weight v d - components (v 0) + E < max |(v 0).re| |(v 0).im| := by
  have h0 : 0 ∈ range (d+1) := by simp
  have htail := small_tail p hp h
  have herror : ‖v 0-p.coeff 0‖ ≤ E := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    exact (Finset.single_le_sum (f := fun j => components (v j - p.coeff j))
      (fun i _ => components_nonneg _) h0).trans he
  have hpeak := components_peak (v 0)
  have ht := norm_sub_le (v 0) (v 0-p.coeff 0)
  rw [sub_sub_cancel] at ht
  let S := (range (d+1)).erase 0
  have hse : ∑ j ∈ S, components (v j-p.coeff j) ≤ E := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        fun _ _ _ => components_nonneg _).trans he
  have hv : ∑ j ∈ S, components (v j) ≤ (3/2)*(‖p.coeff 0‖/31)+E := by
    calc
      _ ≤ ∑ j ∈ S, (3/2*‖p.coeff j‖ + components (v j-p.coeff j)) :=
        Finset.sum_le_sum fun _ _ => components_difference _ _
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left htail (by norm_num)) hse
  unfold weight
  rw [← Finset.sum_erase_add _ _ h0, add_sub_cancel_right]
  unfold S at hv
  linarith

end CertifiedRoots.DyadicRecovery
