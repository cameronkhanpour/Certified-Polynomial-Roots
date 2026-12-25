import CertifiedRoots.AllRoots.JumpWidths
import CertifiedRoots.AllRoots.SingleShift

/-! A single move never builds factorials. Each signed convolution
in the balanced evaluation fits a growing word. -/
noncomputable section
namespace CertifiedRoots.AllRoots.IntegerProduct
open Polynomial Finset DyadicRecovery DyadicRecovery.Plan Grid Traversal
variable {D b k g n u f t : ℕ} {x : ℂ} {p : ℂ[X]} {a : Input}

lemma line_power (hx : components (numerator x 1) ≤ 2) (n i : ℕ) :
    components (((line x)^n).coeff i) ≤ 2^(8*n) := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero,coeff_one]
    split <;> norm_num [components]
  | succ n ih =>
    have anchor := (components_mul (numerator x 1) (((line x)^n).coeff i)).trans
      (mul_le_mul hx (ih i) (components_nonneg _) (by norm_num))
    rw [pow_succ',show 8*(n+1) = 8*n+8 by omega,pow_add]
    have eq : line x * line x^n =
        C (numerator x 1)*line x^n + (C (128:ℂ)*line x^n)*X := by unfold line; ring
    rw [eq,coeff_add,coeff_C_mul]
    refine (components_add ..).trans ((add_le_add anchor ?_).trans (b:=
      2*2^(8*n)+128*2^(8*n)) ?_)
    · cases i with
      | zero => simp [components]
      | succ i =>
        rw [coeff_mul_X,coeff_C_mul]
        simpa using (show components (((128:ℕ):ℂ)*(line x^n).coeff i) ≤ (128:ℕ)*((2:ℝ)^(8*n))
          by rw [scalar]; exact mul_le_mul_of_nonneg_left (ih i) (by positivity))
    · linarith [show (0:ℝ) ≤ 2^(8*n) by positivity]

lemma balanced_inputs (hp : Whole p) (hd : p.natDegree ≤ D) (hc : Bounded D b p.coeff)
    (hx : Exact (numerator x 1)) (hx' : components (numerator x 1) ≤ 2)
    (hk : k ≤ D.size) :
    let w := tree (line x) (lifted D p) k
    Bounded (2^k) (b+25*D+16) w.1.coeff ∧
    ∀ s, Bounded (2^k) (b+25*D+16) (w.2 s).coeff := by
  have lim := (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans (padding_size D)
  have kl : k ≤ D := hk.trans (Nat.size_le.mpr Nat.lt_two_pow_self)
  have h := balanced (line_whole hx) (line_cap x) (lift_whole hp D) k
  have lift (i : ℕ) : components (lifted D p i) ≤ 2^(8*D+b) := by
    by_cases hi : i ≤ D
    · rw [lifted,show (256:ℂ)^(D-i) = ↑((256:ℝ)^(D-i)) by push_cast; rfl,
        Shift.positive_scale (by positivity),pow_add,
        show (256:ℝ) = 2^8 by norm_num,←pow_mul]
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (hc i hi)
        (components_nonneg _) (by positivity)
    · rw [lifted,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (lt_of_not_ge hi)),mul_zero]
      simp [components]
  dsimp only
  constructor
  · intro i _
    rw [h.power]
    exact (line_power hx' _ _).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  intro s i _
  rw [h.formula,finsetSum_coeff]
  refine (components_sum _).trans ?_
  refine (sum_le_card_nsmul _ _ ((2:ℝ)^(8*D+b)*2^(8*2^k)) ?_).trans ?_
  · intro j hj
    rw [coeff_C_mul]
    have := mem_range.mp hj
    exact (components_mul ..).trans (mul_le_mul (lift _)
      ((line_power hx' _ _).trans (pow_le_pow_right₀ (by norm_num) (by omega)))
      (components_nonneg _) (by positivity))
  · rw [card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,←pow_add,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem single_moduli (hv : a.Valid g) (hp : Whole p) (hd : p.natDegree ≤ D)
    (hc : Bounded D (1600*a.L+2) p.coeff) (deg : D ≤ a.degree g)
    (x y : Bool) (hk : k < D.size) :
    let w := tree (line (delta x y)) (lifted D p) k
    block (2^k) w.1.coeff w.1.coeff * 2^(2^k:ℕ).size ≤ 5000*a.L ∧
    ∀ s, block (2^k) w.1.coeff (w.2 s).coeff * 2^(2^k:ℕ).size ≤ 5000*a.L := by
  have hx' : components (numerator (delta x y) 1) ≤ 2 := by
    cases x <;> cases y <;> norm_num [numerator,delta,Trace.offset,components]
  obtain ⟨power,data⟩ := balanced_inputs hp hd hc (delta_exact x y) hx' hk.le
  have len := (Nat.pow_le_pow_right (by decide : 0 < 2) hk.le).trans (padding_size D)
  have d := deg.trans hv.short
  have := a.length_bound
  exact ⟨(modulus_bits power power).trans (by omega),
    fun s => (modulus_bits power (data s)).trans (by omega)⟩

end CertifiedRoots.AllRoots.IntegerProduct
