import CertifiedRoots.BoundsRowEnergy
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# From a dominating linear term in each chart to the two global error bounds
-/

noncomputable section
namespace CertifiedRoots.Bounds.LocalDisk
open Finset

open Polynomial Metric Shift
variable {f : ℂ → ℂ} {x a : ℂ} {r : ℝ}

lemma half (z : ℂ) (h : ‖1-z‖ < ‖z‖) : 1 / 2 < z.re := by
  have hs : ‖1-z‖^2 < ‖z‖^2 := pow_lt_pow_left₀ h (norm_nonneg _) (by decide)
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im] at hs
  nlinarith

/-- A disk with strictly dominant linear part contains a zero.
Use the maximum modulus principle on the exponential of the negative ratio. -/
theorem contains (hr : 0 < r) (hd : DifferentiableOn ℂ f (closedBall x r))
    (h : ∀ y ∈ sphere x r, ‖f y - a*(y-x)‖ < ‖a‖*r) :
    ∃ y ∈ closedBall x r, f y = 0 := by
  by_contra! hn
  let q : ℂ → ℂ := fun y => a*(y-x) / f y
  have hq : DifferentiableOn ℂ q (closedBall x r) := by
    have hf : DifferentiableOn ℂ (fun y => a*(y-x)) (closedBall x r) := by fun_prop
    exact hf.div hd hn
  have hg : DifferentiableOn ℂ (fun y => Complex.exp (-q y)) (closure (closedBall x r)) := by
    rw [isClosed_closedBall.closure_eq]
    exact hq.neg.cexp
  have he : ∀ y ∈ frontier (closedBall x r), ‖Complex.exp (-q y)‖ ≤ Real.exp (-(1/2)) := by
    intro y hy
    rw [frontier_closedBall x hr.ne'] at hy
    have hm : ‖1-q y‖ < ‖q y‖ := by
      have hne := hn y (sphere_subset_closedBall hy)
      rw [show 1-q y = (f y - a*(y-x))/f y by
        unfold q;field_simp]
      unfold q
      rw [norm_div,norm_div,norm_mul,mem_sphere_iff_norm.mp hy]
      exact div_lt_div_of_pos_right (h _ hy) (norm_pos_iff.mpr hne)
    rw [Complex.norm_exp, Complex.neg_re]
    exact Real.exp_le_exp.mpr (neg_le_neg (half _ hm).le)
  have hin : x ∈ closure (closedBall x r) := subset_closure (mem_closedBall_self hr.le)
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_closedBall (x:=x) (r:=r)) hg.diffContOnCl he hin
  have hc : Real.exp (-(1/2)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  simp [q] at hmax
  linarith



variable {n : ℕ} {p q : ℂ[X]}

theorem product (hq : q ≠ 0) (hd : q.natDegree = n)
    {z : Fin n → ℂ} (hz : ∀ i, q.eval (z i) = 0) (hi : Function.Injective z) :
    row q.leadingCoeff z univ = q := by
  classical
  have h : q.roots = (univ.image z).val := by
    apply roots_eq_of_natDegree_le_card_of_ne_zero _ _ hq
    · intro t ht
      obtain ⟨i, _, rfl⟩ := mem_image.mp ht
      exact hz i
    · rw [hd,card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  have he := (IsAlgClosed.splits q).eq_prod_roots
  rw [h] at he
  have hs : ∏ y ∈ univ.image z, (X-C y) = ∏ i, (X-C (z i)) := prod_image hi.injOn
  rw [row,←hs]
  exact he.symm

/-- One chart may use the reciprocal orientation. The map back to a
physical point must cover the full disk used in the witness inequality. -/
structure Chart where
  center : ℂ
  radius : ℝ
  slope : ℂ
  map : ℂ → ℂ
  value : ℂ → ℂ

def Valid (t : Chart) (p : ℂ[X]) (z : ℂ) (ρ : ℝ) : Prop :=
  0 < t.radius ∧ DifferentiableOn ℂ t.value (closedBall t.center t.radius) ∧
  (∀ y ∈ sphere t.center t.radius, ‖t.value y-t.slope*(y-t.center)‖ <
       ‖t.slope‖*t.radius) ∧
  ∀ y ∈ closedBall t.center t.radius, t.value y = 0 →
     p.eval (t.map y) = 0 ∧ ‖z-t.map y‖ ≤ ρ

theorem point {t : Chart} {ρ : ℝ} (ht : Valid t p x ρ) :
    ∃ y, p.eval y = 0 ∧ ‖x-y‖ ≤ ρ := by
  obtain ⟨u,hu,hf⟩ := contains ht.1 ht.2.1 ht.2.2.1
  exact ⟨t.map u,ht.2.2.2 u hu hf⟩



open CertifiedRoots.DyadicRecovery
variable {δ ε ρ μ : ℝ}

lemma one_coeff (q : ℂ[X]) {i : ℕ} (hi : i ≤ n) :
    ‖q.coeff i‖ ≤ two n q := by
  refine (sq_le_sq₀ (norm_nonneg _) (two_nonneg _ _)).mp ?_
  rw [two_sq]
  exact single_le_sum (f := fun k => ‖q.coeff k‖^2)
    (fun _ _ => sq_nonneg _) (mem_range.mpr (by omega))

/-- A bound on absolute coefficient energy controls both tests if scaled
to the smaller endpoint, without computing an envelope. -/
lemma initial (he : 0 ≤ ε)
    (h₀ : μ ≤ ‖p.coeff 0‖) (h₁ : μ ≤ ‖p.coeff n‖)
    (h : two n (q-p) ≤ ε*μ) : Accurate n p q ε := by
  refine ⟨he,h.trans (mul_le_mul_of_nonneg_left (h₁.trans (one_coeff p le_rfl)) he),?_⟩
  intro u hu
  apply peak_le
  intro i hi
  refine (mul_le_mul_of_nonneg_right ((one_coeff _ hi).trans h) (pow_nonneg hu.le i)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ he
  rcases le_total u 1 with hL|hH
  · refine (mul_le_mul_of_nonneg_right h₀ (by positivity)).trans ?_
    have hh := le_peak (Nat.zero_le n) u p
    rw [pow_zero,mul_one] at hh
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hu.le hL)).trans hh
  · refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH hi)
      (norm_nonneg _)).trans (le_peak le_rfl _ _)

lemma inject {y z : Fin n → ℂ} (hs : ∀ i j, i ≠ j → 2*ρ < ‖z i-z j‖)
    (he : ∀ i, ‖z i-y i‖ ≤ ρ) : Function.Injective y := by
  intro i j eq
  by_contra hn
  have h : ‖z i-z j‖ ≤ ρ+ρ := calc
    _ = ‖(z i-y i)+(y j-z j)‖ := by rw [eq,sub_add_sub_cancel]
    _ ≤ ‖z i-y i‖+‖y j-z j‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_sub_rev (y j)]; exact add_le_add (he i) (he j)
  linarith [hs _ _ hn]



/-- Cauchy lower radius. -/
lemma away {L B : ℝ} (hd : q.natDegree = n) (hμ : 0 < μ) (hm : μ ≤ ‖q.coeff 0‖)
    (hB : two n q ≤ B) (hL : 1+B/μ ≤ L) (hx : q.eval x = 0) :
    1 ≤ L*‖x‖ := by
  have h0 := (two_nonneg n q).trans hB
  have h1 : 1 ≤ L := by linarith [div_nonneg h0 hμ.le]
  rcases le_total 1 ‖x‖ with h|h
  · exact one_le_mul_of_one_le_of_one_le h1 h
  have ha : μ ≤ (B*‖x‖)* ∑ i ∈ range n, ‖x‖^i := by
    have he : ‖q.coeff 0‖ = ‖q.eval x - q.coeff 0‖ := by rw [hx,zero_sub,norm_neg]
    refine hm.trans (he.le.trans ?_)
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd.le),sum_range_succ',pow_zero,
        mul_one,add_sub_cancel_right,mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [norm_mul,norm_pow,pow_succ',mul_assoc B]
    exact mul_le_mul_of_nonneg_right ((one_coeff _ (mem_range.mp hi)).trans hB) (by positivity)
  have hb : μ*(1-‖x‖) ≤ B*‖x‖ := by
    refine (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h)).trans ?_
    rw [mul_assoc,show 1-‖x‖ = -(‖x‖-1) by ring,mul_neg,geom_sum_mul]
    nlinarith [mul_nonneg (show 0 ≤ B*‖x‖ by positivity)
      (pow_nonneg (norm_nonneg x) n)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  rw [add_mul,one_mul,div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ hμ,mul_comm]
  exact hb

lemma transfer {L : ℝ} (hρ : 0 ≤ ρ) (_hL : 0 ≤ L) (hδ : 0 ≤ δ) (h1 : δ ≤ 1)
    (hcost : 4*(n:ℝ)*(n+1)*(n*(ρ*L)^2) ≤ δ^2) (c : ℂ)
    {z y : Fin n → ℂ} (hb : ∀ i, 1 ≤ L*‖y i‖) (he : ∀ i, ‖z i-y i‖ ≤ ρ) :
    Accurate n (row c y univ) (row c z univ) δ := by
  let d := fun i => (z i-y i)/y i
  have hn (i) : y i ≠ 0 := by
    intro h
    have := hb i
    norm_num [h] at this
  have hh : RowEnergy.cost univ d ≤ n*(ρ*L)^2 := by
    have hu (i : Fin n) (_ : i ∈ univ) : ‖d i‖^2 ≤ (ρ*L)^2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [show d i = (z i-y i)/y i from rfl,norm_div,
          div_le_iff₀ (norm_pos_iff.mpr (hn i)),mul_assoc]
      exact (he _).trans (le_mul_of_one_le_right hρ (hb i))
    unfold RowEnergy.cost
    simpa using sum_le_sum hu
  have hy : (fun i => (1+d i)*y i) = z := by
    funext i
    rw [add_mul,one_mul,show d i = (z i-y i)/y i from rfl,div_mul_cancel₀ _ (hn i)]
    ring
  have ha := RowEnergy.norms univ c y d hδ h1 (by
    rw [card_univ,Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans hcost)
  dsimp only at ha
  rw [hy,card_univ,Fintype.card_fin] at ha
  exact ⟨hδ,ha.1,ha.2⟩



/-- From n separated disk witnesses, a common polynomial q and a forward
bound in coefficient 2-norm to the final product guarantee. -/
theorem accepted {D B L τ : ℝ} {z : Fin n → ℂ} (t : Fin n → Chart)
    (hd : q.natDegree = n) (hc : q.leadingCoeff = p.coeff n)
    (_hm : 0 < μ) (h₀ : μ ≤ ‖p.coeff 0‖) (h₁ : μ ≤ ‖p.coeff n‖)
    (hbound : two n (q-p) ≤ D) (hsmall : D < μ)
    (he : 0 ≤ ε) (he' : D ≤ ε*μ) (ht : D ≤ τ*two n p)
    (hB : two n p+D ≤ B) (hL : 1+B/(μ-D) ≤ L)
    (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (h1 : δ ≤ 1)
    (hcost : 4*(n:ℝ)*(n+1)*(n*(ρ*L)^2) ≤ δ^2)
    (hw : ∀ i, Valid (t i) q (z i) ρ)
    (hs : ∀ i j, i ≠ j → 2*ρ < ‖z i-z j‖) :
    let R := row (p.coeff n) z univ
    two n (R-p) ≤ ((1+τ)*(1+δ)-1)*two n p ∧
    ∀ u : ℝ, 0 < u → peak n u (R-p) ≤ ((1+ε)*(1+δ)-1)*peak n u p := by
  have hz (i) := point (hw i)
  choose y hy hclose using hz
  have hi := inject hs hclose
  have hq : μ-D ≤ ‖q.coeff 0‖ := by
    have hf := (one_coeff (q-p) (Nat.zero_le n)).trans hbound
    rw [coeff_sub,norm_sub_rev] at hf
    linarith [norm_sub_norm_le (p.coeff 0) (q.coeff 0)]
  have hne : q ≠ 0 := by
    intro eq
    rw [eq,coeff_zero,norm_zero] at hq
    linarith
  have hp := product hne hd hy hi
  have hn : two n q ≤ two n p + D := by
    have hh := two_add n (q-p) p
    rw [sub_add_cancel] at hh
    linarith
  have hB0 := ((two_nonneg n q).trans hn).trans hB
  have hμ := sub_pos.mpr hsmall
  have hL0 : 0 ≤ L := by linarith [div_nonneg hB0 hμ.le]
  have hh := transfer hρ hL0 hδ h1 hcost q.leadingCoeff
    (fun i => away hd hμ hq (hn.trans hB) hL (hy i)) hclose
  rw [hp,hc] at hh
  have g := initial he h₀ h₁ (hbound.trans he')
  refine ⟨?_,(g.chain hh).radial⟩
  have ht' := two_add n (row (p.coeff n) z univ-q) (q-p)
  rw [sub_add_sub_cancel] at ht'
  refine ht'.trans ((add_le_add hh.two_le hbound).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left hn hδ,mul_le_mul_of_nonneg_left ht hδ]



/-- The second-order monomial remainder used by the finite test. -/
theorem power (k : ℕ) {s : ℝ} {y : ℂ} (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) :
    ‖y^k-x^k - (k:ℂ)*x^(k-1)*(y-x)‖ ≤
       ‖y-x‖^2 * (k.choose 2:ℝ) * s^(k-2) := by
  have hs := (norm_nonneg x).trans hx
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases h : k < 2
    · interval_cases k <;> norm_num
      rw [show y^2-x^2-2*x*(y-x)=(y-x)^2 by ring,norm_pow]
    let v := y^k-x^k-(k:ℂ)*x^(k-1)*(y-x)
    have he : y^(k+1)-x^(k+1) - ((k+1:ℕ):ℂ)*x^((k+1)-1)*(y-x) =
        v*y+(k:ℂ)*x^(k-1)*(y-x)^2 := by
      dsimp [v]
      push_cast
      have hi : x^k = x^(k-1)*x := by rw [←pow_succ, Nat.sub_add_cancel (by omega)]
      rw [pow_succ y,pow_succ x,hi]
      ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,norm_pow,Complex.norm_natCast]
    refine (add_le_add (mul_le_mul ih hy (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hx _) (Nat.cast_nonneg _)) (by positivity))).trans_eq ?_
    rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,
      show k+1-2 = k-1 by omega,show k-1 = k-2+1 by omega,pow_succ]
    ring



def tangent (p : ℂ[X]) (n : ℕ) (x : ℂ) :=
  ∑ k ∈ range (n+1), p.coeff k * ((k:ℂ)*x^(k-1))

def curvature (p : ℂ[X]) (n : ℕ) (s : ℝ) :=
  ∑ k ∈ range (n+1), ‖p.coeff k‖ * (k.choose 2:ℝ) * s^(k-2)

theorem remainder {s : ℝ} {y : ℂ} (hd : p.natDegree ≤ n)
    (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) :
    ‖p.eval y-p.eval x - tangent p n x*(y-x)‖ ≤
       ‖y-x‖^2 * curvature p n s := by
  simp only [eval_eq_sum_range' (Nat.lt_succ_of_le hd),tangent,sum_mul,←sum_sub_distrib,
    curvature,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [←mul_sub,mul_assoc (p.coeff i),←mul_sub,norm_mul]
  refine (mul_le_mul_of_nonneg_left (power i hx hy) (norm_nonneg _)).trans_eq ?_
  ring

/-- Test the computed intercept, slope and curvature with a uniform model error. -/
theorem dominates {s e : ℝ} (hd : p.natDegree ≤ n)
    (hr : 0 < r) (hs : ‖x‖+r ≤ s)
    (he : ∀ y ∈ sphere x r, ‖f y - p.eval y‖ ≤ e)
    (ht : ‖p.eval x‖ + r^2 * curvature p n s + e < ‖tangent p n x‖ * r) :
    ∀ y ∈ sphere x r, ‖f y - tangent p n x*(y-x)‖ < ‖tangent p n x‖ * r := by
  intro y hy
  have hxy := mem_sphere_iff_norm.mp hy
  have hh : ‖y‖ ≤ s := by linarith [norm_sub_norm_le y x]
  have hm := remainder hd (show ‖x‖ ≤ s by linarith) hh
  rw [hxy] at hm
  refine lt_of_le_of_lt ?_ ht
  let a := tangent p n x*(y-x)
  calc
    _ = ‖(p.eval x + (p.eval y-p.eval x-a)) + (f y - p.eval y)‖ := by dsimp [a];congr 1;ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
         (add_le_add le_rfl hm)) (he _ hy))

end CertifiedRoots.Bounds.LocalDisk
