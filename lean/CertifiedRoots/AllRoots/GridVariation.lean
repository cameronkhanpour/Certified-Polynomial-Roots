import CertifiedRoots.AllRoots.Readout

/-! Selection reads the constant term and the derivative of the same
integer row. Their joint error pays for the numerical variation test. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Grid
open Polynomial Finset DyadicRecovery DyadicRecovery.Shift DyadicRecovery.Plan Traversal
variable {a : Input} {g n k u f d E B : ℕ} {j : Key} {V p : ℂ[X]} {r : Row}

def slopeValues (B : ℕ) (r : Row) := values B (derivative r.poly).coeff
def value (B : ℕ) (r : Row) := values B r.poly.coeff 0
def variation (B d : ℕ) (r : Row) :=
  ∑ j ∈ range (d+1), (⌊components (slopeValues B r j)*(1/64)^j/side B⌋ : ℝ)*side B

lemma center_close (H : r.Valid true (scaled B p) d k n u f g) :
    ‖p.coeff 0-value B r‖ ≤ side B*r.err := by
  have close := H.close
  rw [split_dist H.degree (H.stored.trans (by have := H.width; have := H.length; omega)),
    ite_eq_left rfl] at close
  have gap := (le_add_of_nonneg_right
    (circle_nonneg _ (by norm_num : (0:ℝ) ≤ 32) _)).trans close
  rw [norm_sub_rev,value,values,←scaled_coeff p B 0,←mul_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (side_pos B)]
  exact mul_le_mul_of_nonneg_left ((Complex.norm_le_abs_re_add_abs_im _).trans gap)
    (side_pos _).le

set_option maxHeartbeats 650000 in
lemma variation_row (hp : p.natDegree ≤ d) (H : r.Valid true (scaled B p) d k n u f g) :
    Screen.Row (derivative p) d (slopeValues B r) (1/64)
      (variation B d r) (side B*r.err) (↑(d+1:ℕ)*side B) := by
  have h := Screen.down (k:=d+1) (c:=fun j => components (slopeValues B r j)*(1/64)^j)
    (side_pos B)
  have he := unscale_close H
  simp only [view,ite_true] at he
  exact ⟨derivative_degree hp,by norm_num,he,h.1,h.2⟩

lemma shift_margin (hE : E ≤ a.high g) :
    1024*side (a.G g) ≤ side E := by
  have gap : E+10 ≤ a.G g := by unfold Input.G Input.J; omega
  have high : (2:ℝ)^E*1024 ≤ 2^a.G g := by
    rw [show (1024:ℝ) = 2^10 by norm_num,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) gap
  unfold side
  field_simp
  linarith

lemma shift_floor (hE : E ≤ a.high g) :
    (↑(a.degree g+1:ℕ):ℝ)*side (fullBits a g) ≤ side E/512 := by
  have step : E+(a.degree g).size+9 ≤ fullBits a g := by
    have := Nat.size_le_size (a.degree_bound g).2
    unfold fullBits Input.G Input.J
    omega
  have hi : (↑(a.degree g+1:ℕ):ℝ) ≤ 2^(a.degree g).size := by
    exact_mod_cast Nat.lt_size_self (a.degree g)
  have high := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) step
  rw [pow_add,pow_add] at high
  unfold side
  field_simp
  linarith only [high,mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (2:ℝ)^E)]

lemma unscale_precise (H : r.Valid true (scaled (fullBits a g) p)
    (a.degree g) (localUnit a g) n k u f) (hn : n ≤ extent a g) :
    1024*(side (fullBits a g)*r.err) ≤
      side (a.G g) + 2*DyadicRecovery.mass (a.degree g) (1/64) (derivative p) := by
  have h := H.precise hn
  rw [scaled_view] at h
  have ten : (1024:ℝ) ≤ 2^Work.decay r.deg := by
    rw [show (1024:ℝ) = 2^10 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by unfold Work.decay; omega)
  rw [mul_left_comm, mul_comm (1024:ℝ)]
  refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ten (Nat.cast_nonneg _)).trans h)
    (side_pos _).le).trans ?_
  rw [mul_add,threshold_scale,←rescale_circle]
  apply add_le_add le_rfl
  unfold circle DyadicRecovery.Shift.mass DyadicRecovery.mass
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [values,scaled_coeff,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by
    change components ((derivative p).coeff i) ≤ _
    linarith [components_bound ((derivative p).coeff i),norm_nonneg ((derivative p).coeff i)])
    (by positivity)

lemma variation_error (H : r.Valid true (scaled (fullBits a g) p)
    (a.degree g) (localUnit a g) n k u f) (hn : n ≤ extent a g) (hE : E ≤ a.high g) :
    (↑(a.degree g+1:ℕ):ℝ)*side (fullBits a g) + side (fullBits a g)*r.err ≤
      (DyadicRecovery.mass (a.degree g) (1/64) (derivative p)+side E)/128 := by
  linarith only [unscale_precise H hn,shift_floor hE,shift_margin hE,side_pos E,
    mass_nonneg (a.degree g) (by norm_num : (0:ℝ) ≤ 1/64) (derivative p)]

lemma small_variation (hp : p.natDegree ≤ a.degree g)
    (H : r.Valid true (scaled (fullBits a g) p) (a.degree g) (localUnit a g) n k u f)
    (hn : n ≤ extent a g) (hE : E ≤ a.high g)
    (low : circle (a.degree g) 1 (derivative p).coeff ≤ 2*side (a.G g)) :
    variation (fullBits a g) (a.degree g) r ≤ 2*side E := by
  have h : DyadicRecovery.mass (a.degree g) (1/64) (derivative p) ≤ 2*side (a.G g) := by
    refine le_trans ?_ ((circle_mono _ (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num)).trans low)
    unfold DyadicRecovery.mass circle DyadicRecovery.Shift.mass
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (Complex.norm_le_abs_re_add_abs_im _) (by positivity)
  linarith only [h,(variation_row hp H).bounds.1,unscale_precise H hn,shift_margin hE,
    side_pos (a.G g)]

end CertifiedRoots.AllRoots.Grid
