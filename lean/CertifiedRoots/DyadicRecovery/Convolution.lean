import CertifiedRoots.DyadicRecovery.Graeffe

/-!
# Propagation of the component error through a rounded root squaring

Keep the even coefficients of P(X)P(-X). Expanding in coefficients
lets the same estimate handle both stored and omitted upper terms.
-/

namespace CertifiedRoots.DyadicRecovery

open Finset Polynomial

lemma components_add (z w : ℂ) :
    components (z+w) ≤ components z + components w := by
  simp only [components, Complex.add_re, Complex.add_im]
  linarith [abs_add_le z.re w.re, abs_add_le z.im w.im]

lemma components_mul (z w : ℂ) :
    components (z*w) ≤ components z * components w := by
  simp only [components, Complex.mul_re, Complex.mul_im]
  have hr := abs_sub (z.re*w.re) (z.im*w.im)
  have hi := abs_add_le (z.re*w.im) (z.im*w.re)
  simp only [abs_mul] at hr hi
  linarith

lemma components_sum {S : Finset ℕ} (f : ℕ → ℂ) :
    components (∑ j ∈ S, f j) ≤ ∑ j ∈ S, components (f j) := by
  induction S using Finset.induction with
  | empty => simp [components]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (components_add ..).trans (add_le_add le_rfl ih)

lemma weight_step {a b c : ℕ → ℂ} (d : ℕ) :
    weight (fun j => a j - c j) d ≤ weight (fun j => a j - b j) d +
      weight (fun j => b j - c j) d := by
  unfold weight
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by
    simpa using components_add (a j - b j) (b j - c j)

lemma weight_symm (a b : ℕ → ℂ) (d : ℕ) :
    weight (fun j => a j - b j) d = weight (fun j => b j - a j) d := by
  unfold weight
  exact Finset.sum_congr rfl fun j _ => by
    simp only [components, Complex.sub_re, Complex.sub_im, abs_sub_comm (a j).re,
      abs_sub_comm (a j).im]

namespace Graeffe

noncomputable def row (a : ℕ → ℂ) (d k : ℕ) : ℂ :=
  ∑ i ∈ range (d+1), ∑ j ∈ range (d+1),
    if i+j=2*k then (-1:ℂ)^j * (a i*a j) else 0

private lemma components_sign (z : ℂ) (j : ℕ) :
    components ((-1:ℂ)^j * z) = components z := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_assoc, neg_one_mul, mul_neg]
    simpa only [components, Complex.neg_re, Complex.neg_im, abs_neg] using ih

private lemma counting (d i j : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (∑ k ∈ range (d+1), if i+j=2*k then s else 0) ≤ s := by
  by_cases he : ∃ k ∈ range (d+1), i+j=2*k
  · obtain ⟨k,hk,he⟩ := he
    rw [Finset.sum_eq_single_of_mem k hk, ite_eq_left he]
    intro l _ hl
    exact ite_eq_right (by omega)
  · rw [Finset.sum_eq_zero (fun k hk => ite_eq_right (fun h => he ⟨k,hk,h⟩))]
    exact hs

theorem row_error (a b : ℕ → ℂ) (d : ℕ) :
    weight (fun j => row a d j - row b d j) d ≤
    (weight a d + weight b d) * weight (fun j => a j - b j) d := by
  let I := range (d+1)
  let f (k i j : ℕ) := if i+j=2*k then (-1:ℂ)^j * (a i*a j-b i*b j) else 0
  have h (k : ℕ) : row a d k - row b d k = ∑ i ∈ I, ∑ j ∈ I, f k i j := by
    unfold row
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i+j=2*k <;> simp [f, h, mul_sub]
  calc
    _ ≤ ∑ k ∈ I, ∑ i ∈ I, ∑ j ∈ I, components (f k i j) := by
      unfold weight
      refine Finset.sum_le_sum fun k _ => ?_
      dsimp only
      rw [h]
      exact (components_sum _).trans (Finset.sum_le_sum fun _ _ => components_sum _)
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, (components (a i)*components (a j-b j) +
                          components (a i-b i)*components (b j)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      have he : (∑ k ∈ I, components (f k i j)) ≤ components (a i*a j-b i*b j) := by
        refine le_trans ?_ (counting d i j (components_nonneg _))
        refine Finset.sum_le_sum fun k _ => ?_
        unfold f
        by_cases hf : i+j=2*k
        · rw [ite_eq_left hf, ite_eq_left hf, components_sign]
        · simp [hf, components]
      rw [show a i*a j-b i*b j = a i*(a j-b j)+(a i-b i)*b j by ring] at he
      exact he.trans ((components_add ..).trans (add_le_add (components_mul ..) (components_mul ..)))
    _ = _ := by
      simp only [I, weight, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      ring

/-- The charge δ covers both component floors at the end of the step.
No degree hypothesis on the stored approximation is required. -/
theorem rounded_step (v a b : ℕ → ℂ) {d : ℕ} {E δ : ℝ}
    (he : weight (fun j => a j-b j) d ≤ E)
    (hδ : weight (fun j => v j-row a d j) d ≤ δ) :
    weight (fun j => v j-row b d j) d ≤ (2*weight a d+E)*E + δ := by
  have hw : weight b d ≤ weight a d + E := by
    refine le_trans ?_ (add_le_add le_rfl he)
    rw [weight_symm]
    unfold weight
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by simpa using components_add (a j) (b j-a j)
  refine (weight_step (a := v) (b := row a d) (c := row b d) d).trans ?_
  rw [add_comm _ δ]
  exact add_le_add hδ ((row_error a b d).trans (mul_le_mul (by linarith) he
    (weight_nonneg _ _) (by linarith [weight_nonneg a d, weight_nonneg b d])))



private lemma sign_pair (i j : ℕ) :
    (-1:ℂ)^i = (-1:ℂ)^(i+j)*(-1:ℂ)^j := by
  rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma row_pair (a : ℕ → ℂ) (d : ℕ) (z : ℂ)
    (i j : ℕ) (hi : i ≤ d) (hj : j ≤ d) :
    (∑ k ∈ range (d+1), (if i+j=2*k then (-1:ℂ)^j * (a i*a j) else 0)*(z^2)^k) =
    ((a i*z^i)*(a j*(-z)^j) + (a i*(-z)^i)*(a j*z^j))/2 := by
  rw [show -z = (-1)*z by ring, mul_pow, mul_pow]
  by_cases he : i+j = 2*((i+j)/2)
  · let k := (i+j)/2
    have hk : k ∈ range (d+1) := by unfold k; simp only [mem_range]; omega
    have hk' : i+j = 2*k := he
    have hs : (-1:ℂ)^i = (-1:ℂ)^j := by
      rw [sign_pair i j, hk', pow_mul]
      norm_num
    rw [Finset.sum_eq_single_of_mem k hk]
    · rw [ite_eq_left hk', ← pow_mul, ← hk', pow_add, hs]
      ring
    intro l _ hl
    rw [ite_eq_right (by omega : i+j ≠ 2*l), zero_mul]
  · have ho : i+j = 2*((i+j)/2)+1 := by omega
    have hs : (-1:ℂ)^i = -(-1:ℂ)^j := by
      rw [sign_pair i j, ho, pow_succ, pow_mul]
      norm_num
    rw [Finset.sum_eq_zero, hs]
    · ring
    intro l _
    rw [ite_eq_right (by omega : i+j ≠ 2*l), zero_mul]

/-- The even coefficient convolution is the exact root-squaring
polynomial, with no multiplicity or distinctness assumptions. -/
theorem eval_row (a : ℕ → ℂ) (d : ℕ) (z : ℂ) :
    (model (row a d) d).eval (z^2) = (model a d).eval z * (model a d).eval (-z) := by
  simp only [eval_model, row, Finset.sum_mul]
  rw [Finset.sum_comm]
  let I := range (d+1)
  let P := fun z : ℂ => ∑ i ∈ I, a i * z^i
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I,
        ((a i*z^i)*(a j*(-z)^j) + (a i*(-z)^i)*(a j*z^j))/2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j hj => row_pair a d z i j
        (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = (P z*P (-z) + P (-z)*P z)/2 := by
      simp only [P, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
    _ = _ := by rw [← Finset.sum_mul]; change _ = P z*P (-z); ring


lemma model_degree (a : ℕ → ℂ) (d : ℕ) : (model a d).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  unfold model
  rw [finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [coeff_C_mul_X_pow, ite_eq_right (by simp only [mem_range] at hi; omega : j ≠ i)]

lemma model_coeff (a : ℕ → ℂ) {d j : ℕ} (hj : j ∈ range (d+1)) :
    (model a d).coeff j = a j := by
  unfold model
  rw [finsetSum_coeff, Finset.sum_eq_single_of_mem j hj]
  · simp
  intro i _ hi
  simp [Ne.symm hi]

noncomputable def exactRows (a : ℕ → ℂ) (d : ℕ) : ℕ → ℕ → ℂ
  | 0 => a
  | k+1 => row (exactRows a d k) d

/-- Two sides of the gap for finite stored rows, with no assumptions
on intermediate coefficients other than the step's rounding charge.
The premises describe the rows continued through the last step even
if an early decision could already be taken. -/
theorem exclusion_gap {d : ℕ} (hd : 1 ≤ d) (a : ℕ → ℂ)
    (v : ℕ → ℕ → ℂ) (E : ℕ → ℝ)
    (hinit : weight (fun j => v 0 j-a j) d ≤ E 0) (he : E 0 ≤ allowance d)
    (hc : 1 ≤ max |(v 0 0).re| |(v 0 0).im|)
    (hc' : max |(v 0 0).re| |(v 0 0).im| ≤ 2)
    (hfloor : ∀ i < rounds d, (2*weight (v i) d+E i)*E i +
      weight (fun j => v (i+1) j-row (v i) d j) d ≤ E (i+1))
    (hnext : ∀ i < rounds d, E (i+1) ≤ (2*weight (v i) d+E i)*E i + allowance d) :
    let accepted := fun i => weight (v i) d - components (v i 0) + E i <
        max |(v i 0).re| |(v i 0).im|
    (∀ i ≤ rounds d, accepted i → ∀ z : ℂ, ‖z‖ ≤ 1 → (model a d).eval z ≠ 0) ∧
    ((∀ z : ℂ, (model a d).eval z = 0 → 16 ≤ ‖z‖) →
      (∀ i ≤ rounds d, E i < 1/64 ∧ weight (v i) d < 2^(d+4*(d.size+6)+8)) ∧
      accepted (rounds d)) := by
  intro accepted
  let p := fun i => model (exactRows a d i) d
  have hdeg (i : ℕ) : (p i).natDegree ≤ d := model_degree _ _
  have hs (i : ℕ) (z : ℂ) : (p (i+1)).eval (z^2) = (p i).eval z * (p i).eval (-z) :=
    eval_row (exactRows a d i) d z
  have herror : ∀ i ≤ rounds d, weight (fun j => v i j-(p i).coeff j) d ≤ E i := by
    intro i hi
    have hinv : ∀ k ≤ rounds d, weight (fun j => v k j-exactRows a d k j) d ≤ E k := by
      intro k hk
      induction k with
      | zero => exact hinit
      | succ k ih =>
        exact (rounded_step (v (k+1)) (v k) (exactRows a d k)
          (ih (by omega)) le_rfl).trans (hfloor k hk)
    refine le_trans (le_of_eq ?_) (hinv i hi)
    unfold weight
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [p, model_coeff _ hj]
  constructor
  · intro i hi hacc z hz hroot
    have hprop : ∀ k, ∃ u : ℂ, ‖u‖ ≤ 1 ∧ (p k).eval u = 0 := by
      intro k
      induction k with
      | zero => exact ⟨z,hz,hroot⟩
      | succ k ih =>
        obtain ⟨u,hu,hu0⟩ := ih
        refine ⟨u^2, ?_, ?_⟩
        · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu
        · rw [hs, hu0, zero_mul]
    obtain ⟨u,hu,hu0⟩ := hprop i
    have hx := (eval_discrepancy (v i) (p i) (hdeg i) hu).trans (herror i hi)
    rw [hu0, sub_zero] at hx
    exact (no_zero (v i) d hacc hu).not_ge hx
  intro hfar
  have hzero : ‖v 0 0-(p 0).coeff 0‖ ≤ allowance d := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    exact (Finset.single_le_sum (f := fun j => components (v 0 j - (p 0).coeff j))
      (fun i _ => components_nonneg _) (by simp : 0 ∈ range (d+1))).trans
        ((herror 0 (Nat.zero_le _)).trans he)
  have hle : allowance d ≤ 1 := by
    unfold allowance
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hmax : max |(v 0 0).re| |(v 0 0).im| ≤ ‖v 0 0‖ :=
    max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
  have hdiff := abs_le.mp ((abs_norm_sub_norm_le ..).trans hzero)
  exact force_exclusion hd p v E (fun i _ => hdeg i) (by linarith)
    (by linarith [components_peak (v 0 0)]) hfar (fun i _ => hs i) herror he hnext

end Graeffe
end CertifiedRoots.DyadicRecovery
