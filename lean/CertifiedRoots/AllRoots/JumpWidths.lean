import CertifiedRoots.AllRoots.RowWidths
import CertifiedRoots.AllRoots.IntegerJump

/-! The factorial branch is used only after the first full block.
Bound the two product inputs, the denominator and the modulus exponent
in terms of the planning parameter L. -/
noncomputable section
namespace CertifiedRoots.AllRoots.IntegerProduct
open Polynomial Finset DyadicRecovery DyadicRecovery.Plan Grid Traversal
variable {a : Input} {g D b n j i : ℕ} {x : ℂ} {p : ℂ[X]}

lemma factorial_bits (hi : i ≤ D) : i.factorial ≤ 2^(D.size*D) := by
  rw [pow_mul]
  exact (Nat.factorial_le hi).trans ((Nat.factorial_le_pow D).trans
    (Nat.pow_le_pow_left (Nat.lt_size_self D).le D))

lemma scalar (t : ℕ) (z : ℂ) : components ((t:ℂ)*z) = t * components z := by
  rw [←Complex.ofReal_natCast,Shift.positive_scale (by positivity)]

lemma left_bounded (hp : Bounded D b p.coeff) :
    Bounded D (D.size*D+b) (Jump.left D p.coeff) := by
  intro i _
  rw [Jump.left,scalar,pow_add]
  exact mul_le_mul (by exact_mod_cast factorial_bits (Nat.sub_le D i))
    (hp _ (Nat.sub_le ..)) (components_nonneg _) (by positivity)

lemma right_bounded (D j : ℕ) (hx : components x ≤ 1) :
    Bounded D (D.size*D+(j+7)*D) (Jump.right D j (numerator x j)) := by
  have hx' : components (numerator x j) ≤ (2:ℝ)^(j+7) := by
    rw [numerator,mul_comm,show (2:ℂ)^(j+7) = ↑((2:ℝ)^(j+7)) by push_cast; rfl,
      Shift.positive_scale (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hx
  intro i hi
  have bound := (Shift.power (numerator x j) i).trans
    (pow_le_pow_left₀ (components_nonneg _) hx' i)
  rw [←pow_mul] at bound
  rw [Jump.right,mul_comm _ ((2:ℂ)^_),show (2:ℂ)^((j+7)*(D-i)) =
      ↑((2:ℝ)^((j+7)*(D-i))) by push_cast; rfl,Shift.positive_scale (by positivity),scalar]
  have hf : (↑(D.factorial/i.factorial):ℝ) ≤ 2^(D.size*D) := by
    exact_mod_cast (Nat.div_le_self D.factorial i.factorial).trans (factorial_bits (le_refl D))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hf bound (components_nonneg _) (by positivity))
    (by positivity)).trans ?_
  rw [←pow_add,←pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left (j+7) hi
  omega

lemma jump_parameters (hv : a.Valid g) (hn : Work.start a ≤ n)
    (hd : D < Work.len a g n) (hj : j ≤ n-12) :
    D ≤ 29*a.L ∧ D.size*D ≤ 10350*a.L ∧ (j+7)*D ≤ 1353*a.L := by
  have h := Work.start_bound a
  have hi : 12 < n := by omega
  have cap := Work.cap_le hv
  have lim : D ≤ a.degree g := by have := Work.len_le a g n; omega
  have width : D*(n-12) ≤ 1150*a.L := by
    unfold Work.len at hd
    rw [ite_eq_right (not_le.mpr hi)] at hd
    exact (Nat.mul_le_mul_right _ (by omega : D ≤ Work.cap a g/(n-12))).trans
      ((Nat.div_mul_le_self ..).trans cap)
  have bit : D.size ≤ 9*(n-12) := by
    have bnd := (Nat.size_le_size (show D ≤ Work.len a g n+2 by omega)).trans (Work.h_small hv n)
    omega
  have deg := lim.trans hv.short
  exact ⟨deg,by nlinarith [Nat.mul_le_mul_right D bit],
    by nlinarith [Nat.mul_le_mul_right D hj]⟩

theorem jump_width (hv : a.Valid g) (hn : Work.start a ≤ n)
    (hd : D < Work.len a g n) (hj : j ≤ n-12)
    (hp : Bounded D (1600*a.L+2) p.coeff) (hx : components x ≤ 1) :
    block D (Jump.left D p.coeff) (Jump.right D j (numerator x j))*2^D.size ≤ 24000*a.L ∧
    ∀ i ≤ D, scale D j i ≤ 2^(24000*a.L) := by
  obtain ⟨deg,bits,depth⟩ := jump_parameters hv hn hd hj
  constructor
  · refine (modulus_bits (left_bounded hp) (right_bounded D j hx)).trans ?_
    have := a.length_bound
    omega
  intro i hi
  unfold scale
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul (factorial_bits hi)
    (factorial_bits (le_refl D)))).trans ?_
  rw [←pow_add,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have : j*i ≤ (j+7)*D := Nat.mul_le_mul (by omega) hi
  omega

theorem full_jump_width {V : ℂ[X]} {sel : Bool} {c : ℂ} {r : Row}
    (H : Full a g sel V n c r) (hv : a.Valid g) (hn : Work.start a ≤ n)
    (last : n ≤ extent a g) (hj : j ≤ Work.stride a g n)
    (hx : components x ≤ (1-side j)/64) :
    block r.deg (Jump.left r.deg r.poly.coeff) (Jump.right r.deg j (numerator x j)) *
        2^r.deg.size ≤ 24000*a.L ∧
    ∀ i ≤ r.deg, scale r.deg j i ≤ 2^(24000*a.L) :=
  jump_width hv hn (H.valid 0 0).width (hj.trans (min_le_left ..))
    ((H.valid 0 0).bounded hv H.chart H.center last).1 (by linarith [side_pos j])

end CertifiedRoots.AllRoots.IntegerProduct
