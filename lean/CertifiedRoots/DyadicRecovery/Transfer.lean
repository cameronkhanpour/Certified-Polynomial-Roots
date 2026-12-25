import CertifiedRoots.DyadicRecovery.Terminal
import CertifiedRoots.Envelope

/-!
# Transfer to the original coefficient vector

After removing exact zeros at the origin, suppose the normalized
perturbed polynomial has a known factorization. A list paired with these
factors satisfies the two global claims below. This proof needs neither
simple roots nor any control on intermediate pairwise distances.
The input to `transfer` is a coefficientwise perturbation, a relative
displacement for each factor and an arbitrary concave log majorant.
It does not assume a bound on any coefficient of the final product.
-/

namespace CertifiedRoots.DyadicRecovery

open Polynomial FastStage2 TropicalStage1
noncomputable section

/-- Coefficient 2-norm through degree `n`, with zeros for missing terms. -/
def two (n : ℕ) (p : ℂ[X]) : ℝ :=
  Real.sqrt (∑ i ∈ Finset.range (n+1), ‖p.coeff i‖^2)

lemma two_nonneg (n : ℕ) (p : ℂ[X]) : 0 ≤ two n p :=
  Real.sqrt_nonneg _

lemma two_sq (n : ℕ) (p : ℂ[X]) :
    two n p ^ 2 = ∑ i ∈ Finset.range (n+1), ‖p.coeff i‖^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma two_add (n : ℕ) (p q : ℂ[X]) : two n (p+q) ≤ two n p + two n q := by
  have hp := two_nonneg n p
  have hq := two_nonneg n q
  have hc : ∑ i ∈ Finset.range (n+1), ‖p.coeff i‖ * ‖q.coeff i‖ ≤
      two n p * two n q := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hsq : two n (p+q)^2 ≤ (two n p + two n q)^2 := by
    rw [two_sq]
    calc
      _ ≤ ∑ i ∈ Finset.range (n+1),
          (‖p.coeff i‖^2 + 2*(‖p.coeff i‖*‖q.coeff i‖) + ‖q.coeff i‖^2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [coeff_add]
        exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans_eq (by ring)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← two_sq, ← two_sq, add_sq]
        linarith
  nlinarith

lemma two_mono {n : ℕ} {p q : ℂ[X]} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ≤ n, ‖p.coeff i‖ ≤ c * ‖q.coeff i‖) :
    two n p ≤ c * two n q := by
  have hd := mul_nonneg hc (two_nonneg n q)
  have hsq : two n p ^ 2 ≤ (c * two n q)^2 := by
    rw [two_sq, mul_pow, two_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h i (Nat.le_of_lt_succ
      (Finset.mem_range.mp hi))) 2
  nlinarith

/-- A uniform row bound proportional to the 1-norm of `p`. -/
lemma two_rows {n : ℕ} {p q : ℂ[X]} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ≤ n, ‖q.coeff i‖ ≤ c * ∑ j ∈ Finset.range (n+1), ‖p.coeff j‖) :
    two n q ≤ ((n:ℝ)+1)*c*two n p := by
  let mass := ∑ j ∈ Finset.range (n+1), ‖p.coeff j‖
  have hs : mass ≤ Real.sqrt ((n:ℝ)+1)*two n p := by
    simpa [mass, two] using Real.sum_mul_le_sqrt_mul_sqrt
      (Finset.range (n+1)) (fun _ => 1) (fun j => ‖p.coeff j‖)
  have ht : 0 ≤ ((n:ℝ)+1)*c*two n p :=
    mul_nonneg (by positivity) (two_nonneg n p)
  have hs' : two n q ^ 2 ≤ (((n:ℝ)+1)*c*two n p)^2 := by
    rw [two_sq]
    calc
      _ ≤ ∑ _i ∈ Finset.range (n+1),
          (c * (Real.sqrt ((n:ℝ)+1)*two n p))^2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans
          (mul_le_mul_of_nonneg_left hs hc)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
            mul_pow c, mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity)]
        ring
  nlinarith

/-- Either endpoint can be raised by a relative amount in `[0,η]`
before restoring the leading coefficient. Interior terms take `x=0`. -/
lemma endpoint_change {x y η : ℝ} (a : ℂ) (hx : 0 ≤ x) (hxe : x ≤ η)
    (hy : 0 ≤ y) (hye : y ≤ η) :
    ‖((((1+x)/(1+y) : ℝ) : ℂ)*a - a)‖ ≤ η * ‖a‖ := by
  have hd : 0 < 1+y := by linarith
  have hr : |(1+x)/(1+y)-1| ≤ η := by
    rw [div_sub_one hd.ne', abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
    constructor <;> nlinarith [mul_nonneg (hx.trans hxe) hy]
  rw [← sub_one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)

/-- Joint, unnormalized error inequalities. -/
structure Near (n : ℕ) (g : ℕ → ℝ) (p q : ℂ[X]) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  norm : two n (q-p) ≤ δ * two n p
  env : ∀ k ≤ n, ‖(q-p).coeff k‖ ≤ δ * Real.exp (g k)

lemma Near.mono {n : ℕ} {g : ℕ → ℝ} {p q : ℂ[X]} {δ ε : ℝ}
    (h : Near n g p q δ) (he : δ ≤ ε) : Near n g p q ε :=
  ⟨h.nonneg.trans he, h.norm.trans (mul_le_mul_of_nonneg_right he (two_nonneg n p)),
   fun k hk => (h.env k hk).trans (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)⟩

lemma initial_near {n : ℕ} {g : ℕ → ℝ} {p q : ℂ[X]} {η : ℝ}
    (ha : ∀ j ≤ n, ‖p.coeff j‖ ≤ Real.exp (g j))
    (he : 0 ≤ η) (h : ∀ j ≤ n, ‖(q-p).coeff j‖ ≤ η * ‖p.coeff j‖) :
    Near n g p q η :=
  ⟨he, two_mono he h, fun j hj => (h j hj).trans
      (mul_le_mul_of_nonneg_left (ha j hj) he)⟩

/-- Changing a single factor costs at most `(n+1)ρ` times the
current size, in both metrics. The extra 1 allows the same simple
row bound at both endpoints. -/
theorem replace_one {n : ℕ} {g : ℕ → ℝ} (hg : IsDiscreteConcave n g)
    {p P Q : ℂ[X]} (ha : ∀ k ≤ n, ‖p.coeff k‖ ≤ Real.exp (g k))
    {z u : ℂ} (hz : z ≠ 0) (hP : P = (X - C z)*Q)
    (hQ : Q.natDegree < n) {ρ δ : ℝ} (hr : 0 ≤ ρ)
    (hu : ‖u-z‖ ≤ ρ * ‖z‖) (h : Near n g p P δ) :
    Near n g p ((X-C u)*Q) ((1+δ)*(1+((n:ℝ)+1)*ρ)-1) := by
  let D := (X-C u)*Q-P
  have hD (j : ℕ) : ‖D.coeff j‖ ≤ ρ * (‖Q.coeff j‖ * ‖z‖) := by
    have he : D = C (z-u)*Q := by unfold D; rw [hP, map_sub]; ring
    rw [he, coeff_C_mul, norm_mul, norm_sub_rev]
    calc
      _ ≤ ρ * ‖z‖ * ‖Q.coeff j‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
      _ = _ := by ring
  have he : (X-C u)*Q-p = D + (P-p) := by unfold D; ring
  have hd := h.nonneg
  have hδ : 0 ≤ 1+δ := by linarith
  have hq (j : ℕ) (hj : n ≤ j) : Q.coeff j = 0 :=
    coeff_eq_zero_of_natDegree_lt (hQ.trans_le hj)
  have hP2 : two n P ≤ (1+δ)*two n p := by
    have t := two_add n (P-p) p
    rw [sub_add_cancel] at t
    linarith [h.norm]
  have hPenv (k : ℕ) (hk : k ≤ n) :
      ‖P.coeff k‖ ≤ (1+δ) * Real.exp (g k) := by
    have t := norm_add_le ((P-p).coeff k) (p.coeff k)
    rw [← coeff_add, sub_add_cancel] at t
    linarith [h.env k hk, ha k hk]
  refine ⟨?_, ?_, ?_⟩
  · have h0 : 0 ≤ ((n:ℝ)+1)*ρ := by positivity
    nlinarith
  · have hrow (j : ℕ) (hj : j ≤ n) :
        ‖D.coeff j‖ ≤ ρ * ∑ k ∈ Finset.range (n+1), ‖P.coeff k‖ := by
      refine (hD j).trans (mul_le_mul_of_nonneg_left ?_ hr)
      rcases hj.lt_or_eq with hj | hj
      · exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)).trans
          (synthetic_div_coeff_bound P Q z hP hq j hj)
      rw [hj, hq _ le_rfl, norm_zero, zero_mul]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    rw [he]
    refine (two_add n D (P-p)).trans ?_
    have ht := (two_rows hr hrow).trans
      (mul_le_mul_of_nonneg_left hP2 (by positivity))
    linarith [h.norm]
  · intro j hj
    obtain ⟨l, hl, hm⟩ := Finset.exists_max_image (Finset.range (n+1))
      (fun k => Real.exp (g k) * ‖z‖^k) (Finset.nonempty_range_iff.mpr (by omega))
    have hmass : ∑ k ∈ Finset.range (n+1), Real.exp (g k) * ‖z‖^k ≤
        ((n:ℝ)+1) * (Real.exp (g l) * ‖z‖^l) := by
      simpa using Finset.sum_le_sum hm
    have hbound : ‖Q.coeff j‖ * ‖z‖ ≤ (1+δ)*((n:ℝ)+1)*Real.exp (g j) := by
      rcases hj.lt_or_eq with hj | hj
      · exact envelope_division g hg hj (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
          P Q z hz _ _ hδ hP (hq _ le_rfl) hPenv hmass
      rw [hj, hq _ le_rfl, norm_zero, zero_mul]
      exact mul_nonneg (mul_nonneg hδ (by positivity)) (Real.exp_pos _).le
    rw [he, coeff_add]
    refine (norm_add_le _ _).trans ?_
    have ht := (hD j).trans (mul_le_mul_of_nonneg_left hbound hr)
    linarith [h.env j hj]

/-- Accumulate the single-factor estimate over any subset of the
list. Factor indices retain multiplicities throughout the argument. -/
theorem paired_product {n : ℕ} (hn : 0 < n) {g : ℕ → ℝ} (hg : IsDiscreteConcave n g)
    (p : ℂ[X]) (ha : ∀ k ≤ n, ‖p.coeff k‖ ≤ Real.exp (g k))
    (a : ℂ) (r u : Fin n → ℂ) (hz : ∀ i, r i ≠ 0)
    {ρ η : ℝ} (hr : 0 ≤ ρ) (hu : ∀ i, ‖u i-r i‖ ≤ ρ * ‖r i‖)
    (h : Near n g p (prodPoly a r) η) (s : Finset (Fin n)) :
    Near n g p (prodPoly a (fun i => if i ∈ s then u i else r i))
      ((1+η)*(1+((n:ℝ)+1)*ρ)^s.card-1) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using h
  | @insert i s hi ih =>
    let v := fun j : Fin n => if j ∈ s then u j else r j
    let w := fun j : Fin n => if j ∈ insert i s then u j else r j
    have hv : v i = r i := by simp [v, hi]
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
    have hstep := replace_one hg ha (hz i) hP (lagrange_degree_lt hn a v i) hr (hu i) ih
    change Near n g p (prodPoly a w) _
    rw [hU, Finset.card_insert_of_notMem hi, pow_succ]
    convert hstep using 1
    ring

/-- Transfer the endpoint and root perturbations to the Euclidean norm
and envelope bounds in `Near`. This estimate uses the factor `n + 1`.
For the all-scale argument in Theorem 4.1, see `Rows.uniform` in
`Largest.lean` and `AllRoots.of_control` in `../AllRoots/Estimates.lean`. -/
theorem transfer {n b B T : ℕ} (hn : 0 < n) (ht : n < 2^T)
    (hB : b+2*T+2 ≤ B) {g : ℕ → ℝ} (hg : IsDiscreteConcave n g)
    (p : ℂ[X]) (ha : ∀ k ≤ n, ‖p.coeff k‖ ≤ Real.exp (g k))
    (r u : Fin n → ℂ) (hz : ∀ i, r i ≠ 0)
    (hd : ∀ i, ‖u i-r i‖ ≤ (1/(2:ℝ)^B)*‖r i‖)
    (t : ℕ → ℝ) (ht0 : ∀ k ≤ n, 0 ≤ t k) (ht1 : ∀ k ≤ n, t k ≤ 1/(2:ℝ)^(b+3))
    (hfactor : ∀ k ≤ n, (prodPoly (p.coeff n) r).coeff k =
      (((1+t k)/(1+t n) : ℝ) : ℂ) * p.coeff k) :
    Near n g p (prodPoly (p.coeff n) u) (1/(2:ℝ)^b) := by
  have hq : Near n g p (prodPoly (p.coeff n) r) (1/(2:ℝ)^(b+3)) := by
    refine initial_near ha (by positivity) fun k hk => ?_
    rw [coeff_sub, hfactor k hk]
    exact endpoint_change _ (ht0 k hk) (ht1 k hk) (ht0 n le_rfl) (ht1 n le_rfl)
  have h := paired_product hn hg p ha _ r u hz (by positivity) hd hq Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin] at h
  have hnt : (n:ℝ)+1 ≤ 2^T := by exact_mod_cast Nat.succ_le_of_lt ht
  have hc : (((n:ℝ)+1)^2) * (1/(2:ℝ)^B) ≤ (1/(2:ℝ)^b)/4 := by
    have hpow : (2:ℝ)^(b+2*T+2) ≤ 2^B := pow_le_pow_right₀ (by norm_num) hB
    rw [pow_add, pow_add, mul_comm 2 T, pow_mul] at hpow
    calc
      _ ≤ ((2:ℝ)^T)^2 * (1/(2:ℝ)^B) := by gcongr
      _ ≤ _ := by field_simp; linarith
  apply h.mono
  calc
    _ ≤ (1+1/(2:ℝ)^(b+3))*(1+↑(n+1 : ℕ)*(1/(2:ℝ)^B))^(n+1)-1 := by
      rw [Nat.cast_add, Nat.cast_one]
      gcongr
      all_goals first | omega | exact le_add_of_nonneg_right (by positivity)
    _ ≤ _ := by
      apply le_of_lt
      apply whole_list (n+1) (by positivity)
      · rw [div_le_one (by positivity)]
        exact one_le_pow₀ (by norm_num)
      · positivity
      · positivity
      · rw [pow_add]; field_simp; norm_num
      · simpa using hc

end
end CertifiedRoots.DyadicRecovery
