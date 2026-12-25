import CertifiedRoots.DyadicRecovery.Terminal

/-!
# Numerical margins of the multiscale search

The hypotheses below are local algebraic estimates for the recovery procedure. They include the nonintegral coefficient
case, the loss of zero-free disk clearance under truncation and
the aggregate charge from repeated shortening. The geometric cover,
Harnack's inequality and the operation count are separate arguments.
-/

namespace CertifiedRoots.DyadicRecovery

/-- A half turn on a power-of-two transform is exactly minus one,
including when 2^a+1 is composite. -/
theorem fermat_half_turn (k h : ℕ) :
    ((2:ZMod (2^(k*h)+1))^k)^h = -1 := by
  rw [← pow_mul, eq_neg_iff_add_eq_zero]
  have H := ZMod.natCast_self (2^(k*h)+1)
  push_cast at H
  exact H

theorem shifted_factor {x : ℝ} (hx : 1 ≤ x) :
    63/65 ≤ (x-1/64)/(x+1/64) := by
  rw [le_div_iff₀ (show 0 < x+1/64 by linarith)]
  linarith

theorem distant_factor {x : ℝ} (hx : 20 ≤ x) :
    4/21 ≤ (x-16)/(x+1) := by
  rw [le_div_iff₀ (show 0 < x+1 by linarith)]
  linarith

/-- Even with five extra counting levels the two traversals fit
the same budget. The bound includes the children of every split. -/
theorem word_visits {m d : ℕ} (hm : 17 ≤ m) :
    1+4*(2561^2*d)*(m+7) ≤ 1+2^25*d*(m+2) := by
  have h : 4*2561^2*(m+7) ≤ 2^25*(m+2) := by omega
  have h' := Nat.mul_le_mul_right d h
  nlinarith

/-- The $1/64$ mass test either bounds the variation, including
the constant rounding loss, or provides the derivative lower bound.
The error on the floored sum may depend on the true local mass. -/
theorem variation_or_slope {μ r s err : ℝ} (hr : 0 < r)
    (he : err ≤ (μ+r)/1024) (h : |s-μ| ≤ err) :
    (s ≤ 2*r → μ/64+err < r/16) ∧ (2*r < s → 3*r/2 < μ) := by
  obtain ⟨a,b⟩ := abs_le.mp h
  constructor <;> intro <;> linarith

/-- Clipping uses a ceiling even when the supplied coefficient is
an integer. The exact model coefficient may lie between grid points.
Here w is the radius weight 32^i. -/
noncomputable def clipped (b e w : ℝ) : ℝ := max 0 (b-(⌈e/w⌉:ℝ))

theorem clip_one {a b e w : ℝ} (ha : 0 ≤ a)
    (hw : 0 < w) (h : (b-a)*w ≤ e) :
    clipped b e w ≤ a ∧ (b-clipped b e w)*w ≤ e+w := by
  unfold clipped
  have h₁ := (le_div_iff₀ hw).mpr h
  have h₂ := Int.le_ceil (e/w)
  have h₃ := Int.ceil_lt_add_one (e/w)
  constructor
  · exact max_le ha (by linarith)
  · have H : b-max 0 (b-(⌈e/w⌉:ℝ)) ≤ e/w+1 := by
      linarith [le_max_right (0:ℝ) (b-(⌈e/w⌉:ℝ))]
    apply (mul_le_mul_of_nonneg_right H hw.le).trans
    rw [add_mul,div_mul_cancel₀ _ hw.ne',one_mul]

/-- Charge the unrounded clipping loss and the extra grid units
in aggregate, including the inherited allowance. -/
theorem clip_all (k : ℕ) (a b w : ℕ → ℝ) {e : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, 0 < w i)
    (h : ∀ i, (b i-a i)*w i ≤ e) (hf : ∑ i ∈ Finset.range k, w i ≤ e) :
    e+∑ i ∈ Finset.range k, (b i-clipped (b i) e (w i))*w i ≤ (k+2:ℝ)*e := by
  have H : ∑ i ∈ Finset.range k, (b i-clipped (b i) e (w i))*w i ≤
      ∑ i ∈ Finset.range k, (e+w i) :=
    Finset.sum_le_sum fun i _ => (clip_one (ha i) (hw i) (h i)).2
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at H
  linarith

/-- The full precision can pay every local charge, including floors
after the final reset and up to d/32 bits of later amplification.
We leave the looser d-bit factor to avoid integer divisions. -/
theorem full_precision (G T d M : ℕ) :
    let a := M.size
    let p := G+T+18+32*d+64*a+320
    let localCharge := 2^(5*d+2*a+4)
    4*(M+1)^2*localCharge*2^d*2^(G+20*d+200) ≤ 2^p := by
  intro a p localCharge
  have h₁ : M+1 ≤ 2^a := Nat.lt_size_self M
  have h₂ : (M+1)^2 ≤ 2^(a*2) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h₁ 2
  calc
    _ ≤ 2^2 * 2^(a*2) * localCharge * 2^d * 2^(G+20*d+200) := by
      rw [show 2^2 = (4:ℕ) by decide]
      gcongr
    _ ≤ 2^p := by
      unfold localCharge
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by dsimp [p]; omega)

/-- Lower bound on the surviving coefficients through degree A+3
after shrinking and optionally differentiating at the descendant. -/
theorem retained_mass (A j u : ℕ) (hj : j ≤ u) :
    (j+7)*(A+3)+j+2 ≤ (u+8)*(A+4) := by
  nlinarith

theorem shortening_margins (A u h : ℕ) (hA : 1 ≤ A) (hh : 2 ≤ h) :
    let H := (u+8)*(A+4)
    let q := 32*(u+8)*(A+4+h)
    1536 ≤ q ∧ 32*H ≤ q ∧ 32*(u+1)*h ≤ q ∧
      32*(A+4) ≤ q ∧ 32*(A+H+4) ≤ 2*q := by
  intro H q
  dsimp [H,q]
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- The two Harnack factors from radii 1 and 16 on the disk of
radius 20. This is the numerical loss used before Rouche's test. -/
theorem harnack_loss {v u center : ℝ} (hu : 0 ≤ u)
    (hi : center ≤ ((20+1)/(20-1))*u)
    (ho : v ≤ ((20+16)/(20-16))*center) :
    v ≤ 10*u := by linarith

/-- A shortened tail, even after subsequent amplification, is less
than 2^-q of the Harnack lower bound, and has the required local
relative error exponent. All powers of two have been cleared. -/
theorem tail_exponents {A H q K : ℕ} (hq : 1536 ≤ q) (ha : 32*(A+4) ≤ q)
    (hh : 32*H ≤ q) (hk : 32*K ≤ q) :
    A+K+10*(A+H+4)+q ≤ 2*q ∧ A+K+H+1+(61*q/32-1) ≤ 2*q := by
  omega

set_option maxRecDepth 4096 in
/-- Strictly decreasing retained degrees make the sum over all
earlier shortenings at most the dyadic tail starting at q. -/
theorem tail_accumulation (q n : ℕ) (hq : 1536 ≤ q) :
    ∑ j ∈ Finset.range n, 1/(2:ℝ)^(61*(q+j)/32-1) <
        1/(2:ℝ)^((3*q+1)/2+100) := by
  let s := (3*q+1)/2+100
  have H : ∀ j : ℕ, 1/(2:ℝ)^(61*(q+j)/32-1) ≤
      1/2^(s+j) - 1/2^(s+(j+1)) := by
    intro j
    have e : s+(j+1) ≤ 61*(q+j)/32-1 := by dsimp [s]; omega
    have h : (2:ℝ)^(s+(j+1)) ≤ 2^(61*(q+j)/32-1) := pow_le_pow_right₀ (by norm_num) e
    apply (one_div_le_one_div_of_le (by positivity) h).trans
    rw [← Nat.add_assoc,pow_succ]
    apply le_of_eq
    field_simp
    ring
  have S : ∀ m : ℕ, ∑ j ∈ Finset.range m, 1/(2:ℝ)^(61*(q+j)/32-1) ≤
      1/2^s - 1/2^(s+m) := by
    intro m
    induction m with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ]
      linarith [H i]
  change _ < 1/(2:ℝ)^s
  have hn : 0 < 1/(2:ℝ)^(s+n) := one_div_pos.mpr (pow_pos (by norm_num) _)
  exact lt_of_le_of_lt (S n) (sub_lt_self (1/(2:ℝ)^s) hn)

end CertifiedRoots.DyadicRecovery
