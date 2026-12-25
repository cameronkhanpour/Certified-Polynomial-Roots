import CertifiedRoots.DyadicRecovery.Transfer

/-!
# A scaled row bound for an arbitrary sequence of factor replacements

Work at an arbitrary positive radius. Each row error consists of a
relative term on that entry and a common allowance proportional to the
mean coefficient magnitude. Neither an envelope nor a separation
hypothesis enters the result.
-/

namespace CertifiedRoots.DyadicRecovery.Rows

open Polynomial FastStage2 Finset

noncomputable section

def wt (R : ℝ) (p : ℂ[X]) (j : ℕ) : ℝ := ‖p.coeff j‖ * R^j

def mass (n : ℕ) (R : ℝ) (p : ℂ[X]) : ℝ := ∑ j ∈ range (n+1), wt R p j

lemma pos {R : ℝ} (h : 0 < R) (p : ℂ[X]) (j : ℕ) : 0 ≤ wt R p j :=
  mul_nonneg (norm_nonneg _) (by positivity)

lemma plus {R : ℝ} (h : 0 < R) (p q : ℂ[X]) (j : ℕ) :
    wt R (p+q) j ≤ wt R p j + wt R q j := by
  unfold wt
  rw [coeff_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)

/-- The scaled polynomial has root z/R. Apply ordinary synthetic
division on the scaled coefficients and cancel the scale in the row. -/
theorem row {n : ℕ} {R : ℝ} (hR : 0 < R)
    {P Q : ℂ[X]} {z : ℂ} (hP : P = (X-C z)*Q) (hd : Q.natDegree < n)
    (j : ℕ) (hj : j ≤ n) :
    ‖Q.coeff j‖ * ‖z‖ * R^j ≤ mass n R P := by
  let r := (R : ℂ)
  have hr : r ≠ 0 := by unfold r; exact_mod_cast hR.ne'
  have hn : ‖r‖ = R := by simp [r,abs_of_pos hR]
  let Z : ℂ[X] := C r * X
  let q : ℂ[X] := C r * Q.comp Z
  have he : P.comp Z = (X-C (z/r))*q := by
    dsimp only [q,Z]
    rw [hP, mul_comp, sub_comp, X_comp, C_comp, ← mul_assoc, sub_mul X _ (C r),
      ← map_mul, div_mul_cancel₀ _ hr, mul_comm X]
  have hz (k : ℕ) (hk : n ≤ k) : q.coeff k = 0 := by
    simp [q,Z,coeff_C_mul,comp_C_mul_X_coeff,coeff_eq_zero_of_natDegree_lt (hd.trans_le hk)]
  rcases hj.lt_or_eq with hj|rfl
  · have h := synthetic_div_coeff_bound _ q (z/r) he hz j hj
    calc
      _ = ‖q.coeff j‖ * ‖z/r‖ := by
        unfold q Z
        rw [coeff_C_mul, comp_C_mul_X_coeff, norm_mul, norm_mul, norm_pow, norm_div, hn]
        field_simp
      _ ≤ ‖q.coeff j‖ * max 1 ‖z/r‖ :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
      _ ≤ _ := by
        apply h.trans
        apply le_of_eq
        exact sum_congr rfl fun i _ => by simp [Z,comp_C_mul_X_coeff,norm_pow,hn,wt]
  · rw [coeff_eq_zero_of_natDegree_lt hd, norm_zero, zero_mul, zero_mul]
    exact sum_nonneg fun i _ => pos hR P i

structure Control (n : ℕ) (R : ℝ) (p q : ℂ[X]) (η δ : ℝ) : Prop where
  eta : 0 ≤ η
  order : η ≤ δ
  rows : ∀ j ≤ n, ((n:ℝ)+1)*wt R (q-p) j ≤
    ((n:ℝ)+1)*η*wt R p j + (δ-η)*mass n R p

variable {n : ℕ} {R η δ : ℝ} {p q : ℂ[X]}

lemma Control.total (h : Control n R p q η δ) (hR : 0 < R) :
    mass n R q ≤ (1+δ)*mass n R p := by
  have hp : 0 < (n:ℝ)+1 := by positivity
  have each (j : ℕ) (hj : j ∈ range (n+1)) :
      ((n:ℝ)+1)*wt R q j ≤ ((n:ℝ)+1)*(1+η)*wt R p j + (δ-η)*mass n R p := by
    have ha := plus hR (q-p) p j
    rw [sub_add_cancel] at ha
    linarith [h.rows j (Nat.le_of_lt_succ (mem_range.mp hj)),
      mul_le_mul_of_nonneg_left ha hp.le]
  have hs := sum_le_sum each
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] at hs
  apply (mul_le_mul_iff_right₀ hp).mp
  unfold mass at *
  linarith

theorem Control.step {P Q : ℂ[X]} (h : Control n R p P η δ) (hR : 0 < R)
    {z u : ℂ} (hP : P = (X-C z)*Q) (hd : Q.natDegree < n)
    {ρ : ℝ} (hr : 0 ≤ ρ) (hu : ‖u-z‖ ≤ ρ * ‖z‖) :
    Control n R p ((X-C u)*Q) η ((1+δ)*(1+((n:ℝ)+1)*ρ)-1) := by
  have hp : 0 ≤ (n:ℝ)+1 := by positivity
  have hδ := h.eta.trans h.order
  refine ⟨h.eta,h.order.trans ?_,fun j hj => ?_⟩
  · nlinarith [mul_nonneg (show 0 ≤ 1+δ by linarith) (mul_nonneg hp hr)]
  let D := C (z-u) * Q
  have he : (X-C u)*Q-p = D + (P-p) := by unfold D; rw [hP,map_sub]; ring
  have hD : wt R D j ≤ ρ * ((1+δ)*mass n R p) := by
    calc
      _ = ‖u-z‖ * ‖Q.coeff j‖ * R^j := by
        unfold wt D
        rw [coeff_C_mul,norm_mul,norm_sub_rev]
      _ ≤ ρ * ‖z‖ * ‖Q.coeff j‖ * R^j := by gcongr
      _ = ρ * (‖Q.coeff j‖ * ‖z‖ * R^j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((row hR hP hd j hj).trans (h.total hR)) hr
  rw [he]
  have hΔ := (plus hR D (P-p) j).trans (add_le_add hD (le_refl _))
  linarith [mul_le_mul_of_nonneg_left hΔ hp,h.rows j hj]

theorem replace {ρ : ℝ} (hn : 0 < n) (hR : 0 < R)
    (a : ℂ) (r u : Fin n → ℂ) (hr : 0 ≤ ρ)
    (hu : ∀ i, ‖u i-r i‖ ≤ ρ * ‖r i‖)
    (h : Control n R p (prodPoly a r) η η) (s : Finset (Fin n)) :
    Control n R p (prodPoly a (fun i => if i ∈ s then u i else r i)) η
        ((1+η)*(1+((n:ℝ)+1)*ρ)^s.card-1) := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert i s hi ih =>
    let v := fun j : Fin n => if j ∈ s then u j else r j
    let w := fun j : Fin n => if j ∈ insert i s then u j else r j
    have hv : v i = r i := by simp [v,hi]
    have hw : w i = u i := by simp [w]
    have hquot : lagrangeQ a w i = lagrangeQ a v i := by
      unfold lagrangeQ
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [w, v, (Finset.mem_erase.mp hj).1]
    have hP : prodPoly a v = (X-C (r i)) * lagrangeQ a v i := by
      rw [prodPoly_eq_mul_lagrangeQ a v i, hv]
    have hU : prodPoly a w = (X-C (u i)) * lagrangeQ a v i := by
      rw [prodPoly_eq_mul_lagrangeQ a w i, hw, hquot]
    have hs := ih.step hR hP (lagrange_degree_lt hn a v i) hr (hu i)
    change Control n R p (prodPoly a w) _ _
    rw [hU, Finset.card_insert_of_notMem hi, pow_succ]
    convert hs using 1
    ring

end
end CertifiedRoots.DyadicRecovery.Rows
