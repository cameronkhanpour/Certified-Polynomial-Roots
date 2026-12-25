import CertifiedRoots.DyadicRecovery.Gain

/-!
# Distant zeros force a successful exclusion within the precision budget

The row invariant is a sum of component errors, with omitted
coefficients padded by zero. Here we prove the error and norm guards
and strict final decision for the prescribed number of steps.
-/

namespace CertifiedRoots.DyadicRecovery.Graeffe

open Finset Polynomial

/-- One exact row, after i root squarings. -/
lemma exact_mass (p : ℂ[X]) {d i : ℕ} (hp : p.natDegree ≤ d)
    (hc : ‖p.coeff 0‖ ≤ (4:ℝ)^(2^i))
    (h : ∀ z : ℂ, p.eval z = 0 → 16^(2^i) ≤ ‖z‖) :
    mass d 1 p ≤ growth d i := by
  have hx := x_range i
  have ht : 0 < 1+x i := by linarith
  have hm := mass_bound p hp 0 (s := 1) (τ := 1/(1+x i)) (by norm_num)
    (by positivity) (by rw [div_le_one ht]; linarith) (by
      intro z hz
      have hh : 1 ≤ x i*‖z‖ := by
        unfold x
        rw [one_div, inv_pow, le_inv_mul_iff₀ (by positivity)]
        simpa using h z hz
      rw [zero_sub, norm_neg, div_mul_eq_mul_div, div_le_iff₀ ht]
      linarith)
  rw [← coeff_zero_eq_eval_zero, one_div, inv_pow, inv_mul_le_iff₀ (by positivity)] at hm
  unfold growth
  rw [mul_comm]
  exact hm.trans (mul_le_mul_of_nonneg_left hc (by positivity))

lemma stored_mass (p : ℂ[X]) (v : ℕ → ℂ) {d : ℕ} {E : ℝ}
    (he : weight (fun j => v j - p.coeff j) d ≤ E) :
    weight v d ≤ 3/2*mass d 1 p + E := by
  calc
    _ ≤ ∑ j ∈ range (d+1), (3/2*‖p.coeff j‖ + components (v j-p.coeff j)) :=
      Finset.sum_le_sum fun j _ => components_difference _ _
    _ ≤ _ := by
      simp only [mass, one_pow, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add le_rfl he

theorem normalized_constant {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 1-allowance d ≤ c) :
    1/2 ≤ c^(2^rounds d) := by
  have hh : 2*(2^rounds d) ≤ 2^bits d := by
    have h : 2^rounds d ≤ 2*(d.size+4) := (graeffe_growth hd).2.1
    have ht := Nat.lt_two_pow_self (n := 4*(d.size+4))
    have hn : 4*(d.size+4) ≤ bits d := by unfold bits; omega
    exact le_trans (by omega : 2*(2^rounds d) ≤ 4*(d.size+4))
      (ht.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hn))
  have h : (↑(2^rounds d : ℕ):ℝ)*allowance d ≤ 1/2 := by
    unfold allowance
    have hb : (2:ℝ)*(↑(2^rounds d : ℕ):ℝ) ≤ 2^bits d := by exact_mod_cast hh
    field_simp
    linarith
  have ha : allowance d ≤ 1 := by
    unfold allowance
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  apply le_trans _ (pow_le_pow_left₀ (by linarith) hc (2^rounds d))
  have hpow := one_add_mul_le_pow (a := -(allowance d)) (by linarith) (2^rounds d)
  rw [sub_eq_add_neg]
  linarith

/-- The root-free outer disk suffices. There is no hypothesis on a
root separation or a lower bound on a derivative. -/
theorem force_exclusion {d : ℕ} (hd : 1 ≤ d)
    (p : ℕ → ℂ[X]) (v : ℕ → ℕ → ℂ) (E : ℕ → ℝ)
    (hdeg : ∀ i ≤ rounds d, (p i).natDegree ≤ d)
    (hc : 1-allowance d ≤ ‖(p 0).coeff 0‖) (hc' : ‖(p 0).coeff 0‖ ≤ 4)
    (hfar : ∀ z : ℂ, (p 0).eval z = 0 → 16 ≤ ‖z‖)
    (hs : ∀ i < rounds d, ∀ z : ℂ, (p (i+1)).eval (z^2) = (p i).eval z * (p i).eval (-z))
    (he : ∀ i ≤ rounds d, weight (fun j => v i j - (p i).coeff j) d ≤ E i)
    (h0 : E 0 ≤ allowance d)
    (hn : ∀ i < rounds d, E (i+1) ≤ (2*weight (v i) d+E i)*E i + allowance d) :
    (∀ i ≤ rounds d, E i < 1/64 ∧ weight (v i) d < 2^(d+4*(d.size+6)+8)) ∧
    (let k := rounds d
     weight (v k) d - components (v k 0) + E k < max |(v k 0).re| |(v k 0).im|) := by
  have hdist : ∀ i ≤ rounds d, ∀ z : ℂ, (p i).eval z = 0 → 16^(2^i) ≤ ‖z‖ := by
    intro i hi
    induction i with
    | zero => simpa using hfar
    | succ i ih =>
      rw [pow_succ, pow_mul]
      exact squared_clearance (by positivity) (p i) _ (ih (by omega)) (hs i hi)
  have hconst : ∀ i ≤ rounds d, ‖(p i).coeff 0‖ = ‖(p 0).coeff 0‖^(2^i) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hh := hs i hi 0
      rw [zero_pow (by decide : 2 ≠ 0), neg_zero, ← coeff_zero_eq_eval_zero,
        ← coeff_zero_eq_eval_zero] at hh
      rw [hh, norm_mul, ih (by omega), pow_succ (2:ℕ), pow_mul, sq]
  have hm : ∀ i ≤ rounds d, weight (v i) d ≤ 3/2*growth d i + E i := by
    intro i hi
    have hb := exact_mass (p i) (hdeg i hi)
      ((hconst i hi).le.trans (pow_le_pow_left₀ (norm_nonneg _) hc' _)) (hdist i hi)
    exact (stored_mass (p i) (v i) (he i hi)).trans
      (add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num)) le_rfl)
  have hb : ∀ i ≤ rounds d, E i < 1/64 := by
    refine bounded_error hd E h0 ?_
    intro i hi hei
    have hp := (weight_nonneg _ _).trans (he i hi.le)
    exact (hn i hi).trans (add_le_add (mul_le_mul_of_nonneg_right
      (by linarith [hm i hi.le, growth_lower d i]) hp) le_rfl)
  constructor
  · intro i hi
    refine ⟨hb i hi, ?_⟩
    linarith [growth_upper hd hi, growth_lower d i, hm i hi, hb i hi]
  · refine final_exclusion (p (rounds d)) _ (hdeg _ le_rfl)
      (after_squaring p hd hfar hs) ?_ (he _ le_rfl) (hb _ le_rfl).le
    rw [hconst _ le_rfl]
    exact normalized_constant hd hc

end CertifiedRoots.DyadicRecovery.Graeffe
