import CertifiedRoots.DyadicRecovery.Cell

/-!
# Controlling Taylor coefficients at the last subdivision level

Work directly with the finite coefficient vector of the model. At radius
1/(4·2^T) its translated coefficient mass is at most twice the original
mass. Scaling back to the terminal radius gives a quadratic gain on every
term of order at least two. The estimates below use this mass bound
at the last level of subdivision.
-/

namespace CertifiedRoots.DyadicRecovery

open Finset Polynomial

noncomputable def jet (a : ℕ → ℂ) (d : ℕ) (w : ℂ) (h : ℝ) (j : ℕ) : ℂ :=
  ∑ i ∈ range (d+1), a i * ((h:ℂ)^j * w^(i-j) * (i.choose j : ℂ))

lemma padded_binomial {R : Type*} [CommSemiring R] (x y : R) {i d : ℕ} (hid : i ≤ d) :
    (∑ j ∈ range (d+1), x^j * y^(i-j) * (i.choose j : R)) = (x+y)^i := by
  rw [add_pow]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hid))
  intro j _ hj
  have hij : i < j := by simp only [mem_range] at hj; omega
  simp [Nat.choose_eq_zero_of_lt hij]

lemma eval_jet (a : ℕ → ℂ) (d : ℕ) (w : ℂ) (h : ℝ) (z : ℂ) :
    (∑ j ∈ range (d+1), jet a d w h j*z^j) =
      ∑ i ∈ range (d+1), a i * (w + (h:ℂ)*z)^i := by
  unfold jet
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hid : i ≤ d := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [add_comm w, ← padded_binomial ((h:ℂ)*z) w hid, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow]
  ring

private lemma jet_monotone {h r : ℝ} (hh : 0 ≤ h) (hhr : h ≤ r) (hr : 0 < r)
    {j : ℕ} (hj : 2 ≤ j) :
    h^j ≤ (h/r)^2*r^j := by
  calc
    _ = (h/r)^j*r^j := by rw [← mul_pow, div_mul_cancel₀ _ hr.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one
             (by positivity) ((div_le_one hr).mpr hhr) hj) (by positivity)

lemma enlarged_mass {i d : ℕ} {r : ℝ} {w : ℂ} (hi : i ≤ d)
    (hr : 0 < r) (hd : d*(2*r) ≤ (1:ℝ)/2) (hw : ‖w‖ ≤ 1+r) :
    (r + ‖w‖)^i ≤ 2 := by
  have hm : (i:ℝ)*(2*r) ≤ 1/2 :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)) hd
  have hp := finite_product i (x := 2*r) (by positivity)
  have hb := mul_le_mul_of_nonneg_right (show 1/2 ≤ 1-i*(2*r) by linarith)
    (show 0 ≤ (1+2*r)^i by positivity)
  exact (pow_le_pow_left₀ (by positivity) (show r+‖w‖ ≤ 1+2*r by linarith) i).trans
    (by linarith)

private lemma jet_at_scale (a : ℕ → ℂ) (d : ℕ) (w : ℂ)
    {h r : ℝ} (hh : 0 ≤ h) (hhr : h ≤ r) (hr : 0 < r)
    (hd : (d:ℝ)*(2*r) ≤ 1/2) (hw : ‖w‖ ≤ 1+r) :
    (∑ j ∈ ((range (d+1)).erase 1).erase 0, ‖jet a d w h j‖) ≤
    (h/r)^2 * ((∑ i ∈ range (d+1), ‖a i‖)*2) := by
  let U := ((range (d+1)).erase 1).erase 0
  let term (j i : ℕ) := ‖a i‖ * (r^j * ‖w‖^(i-j) * (i.choose j:ℝ))
  have hu : U ⊆ range (d+1) := (erase_subset _ _).trans (erase_subset _ _)
  calc
    _ ≤ ∑ j ∈ U, (h/r)^2 * ∑ i ∈ range (d+1), term j i := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj2 : 2 ≤ j := by
        simp only [mem_erase, mem_range] at hj
        omega
      unfold jet
      rw [Finset.mul_sum]
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
      simp only [term, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hh]
      calc
        _ ≤ ‖a i‖ * ((h/r)^2 * r^j * ‖w‖^(i-j) * (i.choose j:ℝ)) := by
          gcongr
          exact jet_monotone hh hhr hr hj2
        _ = _ := by ring
    _ ≤ ∑ j ∈ range (d+1), (h/r)^2 * ∑ i ∈ range (d+1), term j i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hu
      intro j _ _
      unfold term
      positivity
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_mul]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (sq_nonneg _)
      have hid : i ≤ d := Nat.le_of_lt_succ (mem_range.mp hi)
      unfold term
      rw [← Finset.mul_sum, padded_binomial r ‖w‖ hid]
      exact mul_le_mul_of_nonneg_left (enlarged_mass hid hr hd hw) (norm_nonneg _)

/-- The factor 2^(2*T) in a monomial bound cancels with the two
degree factors reserved in the actual chart budget C. -/
theorem jet_tail (a : ℕ → ℂ) (d : ℕ) (w : ℂ) {m C T : ℕ}
    (hd : d ≤ 2^T) (hm : T+6 ≤ m)
    (hw : ‖w‖ ≤ 1+1/(2:ℝ)^m)
    (hmass : (∑ i ∈ range (d+1), ‖a i‖)*((2:ℝ)^T)^2 ≤ 2^C) :
    (∑ j ∈ ((range (d+1)).erase 1).erase 0, ‖jet a d w (1/2^m) j‖) ≤
    32 * (2^C*(1/(2:ℝ)^m)^2) := by
  let r : ℝ := 1/(4*2^T)
  have hr : 0 < r := by unfold r; positivity
  have hh : 1/(2:ℝ)^m ≤ r := by
    have hb : (2:ℝ)^(T+6) ≤ 2^m := pow_le_pow_right₀ (by norm_num) hm
    rw [pow_add] at hb
    unfold r
    exact one_div_le_one_div_of_le (by positivity) (by linarith [show 0 < (2:ℝ)^T by positivity])
  have hd' : (d:ℝ)*(2*r) ≤ 1/2 := by
    have h : (d:ℝ) ≤ 2^T := by exact_mod_cast hd
    unfold r
    field_simp
    linarith
  refine (jet_at_scale a d w (by positivity) hh hr hd' (by linarith)).trans ?_
  unfold r
  calc
    _ = 32 * (((∑ i ∈ range (d+1), ‖a i‖)*((2:ℝ)^T)^2) * (1/(2:ℝ)^m)^2) := by
      rw [div_div_eq_mul_div, div_one]
      ring
    _ ≤ _ := by gcongr


noncomputable def model (a : ℕ → ℂ) (d : ℕ) : ℂ[X] :=
  ∑ i ∈ range (d+1), C (a i)*X^i

lemma eval_model (a : ℕ → ℂ) (d : ℕ) (z : ℂ) :
    (model a d).eval z = ∑ i ∈ range (d+1), a i*z^i := by
  simp [model, eval_finsetSum]

lemma model_jet (a : ℕ → ℂ) (d : ℕ) (w : ℂ) (h : ℝ) :
    model (jet a d w h) d = (model a d).comp (C w + C (h:ℂ)*X) := by
  apply Polynomial.funext
  intro z
  rw [eval_comp, eval_model, eval_jet, eval_model, eval_add, eval_mul, eval_X, eval_C, eval_C]

lemma local_slope (a : ℕ → ℂ) (d : ℕ) (w z : ℂ) (h : ℝ) :
    (derivative (model (jet a d w h) d)).eval z =
      (derivative (model a d)).eval (w+(h:ℂ)*z) * h := by
  rw [model_jet, derivative_comp, eval_mul, eval_comp]
  simp
  exact mul_comm _ _

lemma slope_factor (j : ℕ) {u : ℂ} (hu : ‖u‖ ≤ 1/2) :
    (j:ℝ) * ‖u‖^(j-1) ≤ 1 := by
  cases j with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel]
    have hk : ((k+1:ℕ):ℝ) ≤ 2^k := by
      exact_mod_cast (Nat.lt_two_pow_self (n := k))
    calc
      _ ≤ (2:ℝ)^k * (1/2:ℝ)^k := by gcongr
      _ = 1 := by rw [← mul_pow]; norm_num

theorem linear_error (c : ℕ → ℂ) {d : ℕ} (hd : 0 < d)
    {u : ℂ} (hu : ‖u‖ ≤ 1/2) :
    ‖(derivative (model c d)).eval u - c 1‖ ≤
      ∑ j ∈ ((range (d+1)).erase 1).erase 0, ‖c j‖ := by
  have h1 : 1 ∈ range (d+1) := by simp; omega
  have h0 : 0 ∈ (range (d+1)).erase 1 := by simp
  have he : (derivative (model c d)).eval u =
      ∑ j ∈ range (d+1), c j * (j:ℂ) * u^(j-1) := by
    simp only [model, map_sum, eval_finsetSum, derivative_C_mul_X_pow, eval_mul,
      eval_C, eval_pow, eval_X]
  rw [he, ← Finset.sum_erase_add _ _ h1, ← Finset.sum_erase_add _ _ h0]
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.cast_one, mul_one,
    Nat.sub_self, pow_zero, add_sub_cancel_right]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, mul_assoc]
  exact mul_le_of_le_one_right (norm_nonneg _) (slope_factor j hu)

theorem constant_error (c : ℕ → ℂ) {d : ℕ} (hd : 0 < d)
    {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖c 0‖ ≤ ‖(model c d).eval u‖ + ‖c 1‖*‖u‖ +
      ∑ j ∈ ((range (d+1)).erase 1).erase 0, ‖c j‖ := by
  have h1 : 1 ∈ range (d+1) := by simp; omega
  have h0 : 0 ∈ (range (d+1)).erase 1 := by simp
  let rest := ∑ j ∈ ((range (d+1)).erase 1).erase 0, c j*u^j
  have he : (model c d).eval u - c 1*u - rest = c 0 := by
    rw [eval_model, ← Finset.sum_erase_add _ _ h1, ← Finset.sum_erase_add _ _ h0]
    unfold rest
    rw [pow_zero, mul_one, pow_one, add_sub_cancel_right, add_sub_cancel_left]
  have ht : ‖rest‖ ≤ ∑ j ∈ ((range (d+1)).erase 1).erase 0, ‖c j‖ := by
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)
  rw [← he]
  refine (norm_sub_le ..).trans (add_le_add ?_ ht)
  simpa only [norm_mul] using norm_sub_le ((model c d).eval u) (c 1*u)


private lemma slope_allowance {T J C m : ℕ} (ht : T+6 ≤ C) :
    (2:ℝ)^(T+6)*(1/(2:ℝ)^(m+J+20))*(1/(2:ℝ)^m) ≤
      2^C*(1/(2:ℝ)^m)^2 := by
  rw [sq, ← mul_assoc]
  have hb : (2:ℝ)^(T+6) ≤ 2^C := pow_le_pow_right₀ (by norm_num) ht
  have hc : 1/(2:ℝ)^(m+J+20) ≤ 1/2^m :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  gcongr

/-- From the value and derivative approximation at the covered point,
the uniform error on the circle and the dyadic translation error,
deduce the terminal guarantee. In the implementation `D` is the
coefficient budget C and `m = J+D+24+(τ+T+2)`, where `τ ≥ 3` and `T ≥ 1`. -/
theorem covered_disk (p : ℂ[X]) (origin scale : ℂ) (hs : scale ≠ 0)
    (a v : ℕ → ℂ) (w u : ℂ) {d m J D T : ℕ} {α : ℝ}
    (h1 : 0 < d) (hd : d ≤ 2^T) (hm : J+D+30 ≤ m) (ht : T+6 ≤ D)
    (ha : 1/(2:ℝ)^J ≤ α) (hu : ‖u‖ ≤ 3/8)
    (hmass : (∑ i ∈ range (d+1), ‖a i‖)*((2:ℝ)^T)^2 ≤ 2^D) :
    let h := 1/(2:ℝ)^m
    let ξ := 1/(2:ℝ)^(m+J+20)
    let c := jet a d w h
    ‖w‖ ≤ 1+h →
    ‖(model a d).eval (w+(h:ℂ)*u)‖ ≤ ξ →
    |‖(derivative (model a d)).eval (w+(h:ℂ)*u)‖ - α| ≤ 2^(T+6)*ξ →
    (∀ z : ℂ, ‖z‖ = 1 →
      ‖p.eval (origin+scale*z) - (model a d).eval (w+(h:ℂ)*z)‖ ≤ ξ) →
    (∑ j ∈ range (d+1), components (v j-c j) ≤ ξ) →
    (∑ j ∈ (range (d+1)).erase 1, components (v j)) + ξ + ξ + α*h/10 <
      max |(v 1).re| |(v 1).im| ∧
    ∃ a : ℂ, ‖a-origin‖ < ‖scale‖ ∧ p.eval a = 0 ∧ (derivative p).eval a ≠ 0 ∧
      ∀ y : ℂ, ‖y-origin‖ ≤ ‖scale‖ → p.eval y = 0 → y = a := by
  intro h ξ c hw hzero hslope hcircle htr
  let Q : ℝ := 2^D*h^2
  have hh : 0 < h := by unfold h; positivity
  have hx : 0 < ξ := by unfold ξ; positivity
  have hq : 0 ≤ Q := by unfold Q; positivity
  have htail : (∑ j ∈ ((range (d+1)).erase 1).erase 0, ‖c j‖) ≤ 32*Q :=
    jet_tail a d w hd (by omega) hw hmass
  have hdiff : |‖(derivative (model c d)).eval u‖ - α*h| ≤ Q := by
    unfold c
    rw [local_slope, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh,
      ← sub_mul, abs_mul, abs_of_pos hh]
    exact (mul_le_mul_of_nonneg_right hslope hh.le).trans (slope_allowance ht)
  have hl : |‖c 1‖-α*h| ≤ 33*Q := by
    have hb : |‖(derivative (model c d)).eval u‖ - ‖c 1‖| ≤ 32*Q :=
      (abs_norm_sub_norm_le ..).trans ((linear_error c h1 (by linarith : ‖u‖ ≤ 1/2)).trans htail)
    rw [abs_le] at hb hdiff ⊢
    constructor <;> linarith
  have hz : ‖(model c d).eval u‖ ≤ ξ := by
    unfold c
    rw [model_jet, eval_comp, eval_add, eval_mul, eval_X, eval_C, eval_C]
    exact hzero
  have hc : (2:ℝ)^(D+6)*h^2 = 64*Q := by
    unfold Q
    rw [pow_add]
    ring
  rw [abs_le] at hl
  refine budgeted_disk p origin scale hs (T := T) (J := J) (C := D+6) (m := m)
    (by omega) (by omega) ha c v (k := d+1) (by omega) ?_ htr ?_ ?_ ?_
  · intro z hz'
    unfold c
    rw [eval_jet, ← eval_model]
    exact hcircle z hz'
  · have hrest := constant_error c h1 (by linarith : ‖u‖ ≤ 1)
    have huv := mul_le_mul_of_nonneg_left hu (norm_nonneg (c 1))
    change ‖c 0‖ ≤ 3*α*h/8+2^(D+6)*h^2+ξ
    linarith
  · change h*(α-2^(D+6)*h-2^(T+6)*ξ) ≤ ‖c 1‖
    linarith [show 0 ≤ h*2^(T+6)*ξ by positivity]
  · change _ ≤ 8*(2^(D+6)*h^2)
    linarith

end CertifiedRoots.DyadicRecovery
