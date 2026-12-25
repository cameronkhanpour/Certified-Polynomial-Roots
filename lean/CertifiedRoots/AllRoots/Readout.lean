import CertifiedRoots.AllRoots.GridTree

/-! Return from integer grid units to the translated chart polynomial. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Grid
open Polynomial Finset DyadicRecovery DyadicRecovery.Shift DyadicRecovery.Plan Traversal
variable {a : Input} {g n k u f d B : ℕ} {sel : Bool} {j : Key} {V p : ℂ[X]} {r : Row}

def scaled (B : ℕ) (p : ℂ[X]) := C ((2:ℂ)^B)*p

lemma scaled_view (sel : Bool) (B : ℕ) (p : ℂ[X]) :
    view sel (scaled B p) = scaled B (view sel p) := by
  cases sel
  · rfl
  simp only [view,ite_true,scaled,derivative_mul,derivative_C,zero_mul,zero_add]

lemma scaled_coeff (p : ℂ[X]) (B i : ℕ) :
    (side B:ℂ)*(scaled B p).coeff i = p.coeff i := by
  rw [scaled,coeff_C_mul,←mul_assoc]
  simp [side]

lemma threshold_scale (a : Input) (g : ℕ) :
    side (fullBits a g)*threshold a g = side (a.G g) := by
  unfold side
  rw [←threshold_eq]
  have : (0:ℝ) < threshold a g := by unfold threshold; positivity
  field_simp

def values (B : ℕ) (v : ℕ → ℂ) (i : ℕ) := (side B:ℂ)*v i

lemma rescale_circle (x : ℕ → ℂ) (B d : ℕ) (R : ℝ) :
    circle d R (values B x) = side B*circle d R x := by
  unfold circle DyadicRecovery.Shift.mass
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [values,positive_scale (side_pos B).le,mul_assoc]

lemma unscale_error (v : ℕ → ℂ) (p : ℂ[X]) (B d : ℕ) (R : ℝ) :
    circle d R (fun i => values B v i-p.coeff i) =
      side B*circle d R (fun i => v i-(scaled B p).coeff i) := by
  rw [←rescale_circle]
  congr 1
  funext i
  simp only [values,mul_sub,scaled_coeff]

lemma side_unit (v : ℕ → ℂ) (d : ℕ) : DyadicRecovery.weight v d = circle d 1 v := by
  simp [circle,DyadicRecovery.Shift.mass,DyadicRecovery.weight]

lemma unscale_mass (p : ℂ[X]) (B d : ℕ) :
    circle d 1 p.coeff = side B*circle d 1 (scaled B p).coeff := by
  rw [←rescale_circle]
  exact congrArg (circle d 1) (funext (fun i => (scaled_coeff p B i).symm))

lemma unscale_close (H : r.Valid sel (scaled B p) d k n u f g) :
    DyadicRecovery.weight (fun i => values B (view sel r.poly).coeff i - (view sel p).coeff i) d ≤
      side B*r.err := by
  have close := H.approx.close
  rw [scaled_view] at close
  rw [side_unit,unscale_error]
  exact mul_le_mul_of_nonneg_left ((circle_mono _ (by norm_num) (by norm_num)).trans close)
    (side_pos _).le

lemma terminal_error (t : Tree a g sel V) (hj : j ∈ cells t.branch t.stop) :
    side (fullBits a g)*(t.row t.stop j).err ≤ side (a.G g) := by
  have full := t.final_full hj
  have base := budget_le t.limit (a.degree g)
  rw [budget,Nat.sub_self,pow_zero,mul_one] at base
  rw [full.error,Nat.cast_mul,Nat.cast_add,Nat.cast_one,←threshold_scale]
  exact mul_le_mul_of_nonneg_left (base.trans (div_le_self (by positivity)
    (one_le_pow₀ (by norm_num)))) (side_pos _).le

lemma Tree.inner (t : Tree a g sel V) (hn : n < t.stop) (hj : j ∈ cells t.branch n)
    (big : t.high n j) (hc : t.clear n j) :
    ∀ z, (view sel (localPoly V n j)).eval z = 0 → 1 ≤ ‖z‖ := by
  intro z hz
  apply le_of_lt
  apply (t.gap hn hj big).1 hc
  change (view sel (scaled (fullBits a g) (localPoly V n j))).eval z = 0
  rw [scaled_view,scaled,eval_mul,hz,mul_zero]

lemma Tree.tiny (t : Tree a g sel V) (hn : n ≤ t.stop) (hj : j ∈ cells t.branch n)
    (low : ¬t.high n j) :
    circle (a.degree g) 1 (view sel (localPoly V n j)).coeff ≤ 2*side (a.G g) := by
  have e := ((t.valid hn hj).cutoff t.limit).1 low
  rw [unscale_mass _ (fullBits a g),←scaled_view,←threshold_scale,mul_left_comm]
  exact mul_le_mul_of_nonneg_left e (side_pos _).le

end CertifiedRoots.AllRoots.Grid
