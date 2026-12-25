import CertifiedRoots.AllRoots.Driver
import Mathlib.Analysis.MeanInequalities

/-! Interpolation with two anchors per row. No concavity or
optimality assumption on the chosen knots is needed. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Anchor
open Polynomial Finset DyadicRecovery.Rows
variable {p q : ℂ[X]} {n : ℕ} {ε : ℝ}

structure Row where
  left : ℕ
  right : ℕ
  t : ℝ
  cost : ℝ
  lo : 0 ≤ t
  hi : t ≤ 1
  nn : 0 ≤ cost

def Row.pay (r : Row) (j : ℕ) : ℝ :=
  (if j = r.left then (1-r.t)*r.cost else 0) + (if j = r.right then r.t*r.cost else 0)

lemma Row.positive (r : Row) (j : ℕ) : 0 ≤ r.pay j := by
  have h := sub_nonneg.mpr r.hi
  have := r.lo
  have := r.nn
  unfold pay
  split_ifs <;> positivity

lemma Row.total (r : Row) (hl : r.left ≤ n) (hr : r.right ≤ n) (v : ℕ → ℝ) :
    ∑ j ∈ range (n+1), r.pay j * v j =
      r.cost * ((1-r.t)*v r.left + r.t*v r.right) := by
  simp [pay,add_mul,ite_mul,sum_add_distrib,Nat.lt_succ_of_le hl,Nat.lt_succ_of_le hr]
  ring

lemma geometric {R : ℝ} (hR : 0 < R) (r : Row) {i : ℕ}
    (index : (1-r.t)*r.left + r.t*r.right = i) :
    (‖p.coeff r.left‖ ^ (1-r.t) * ‖p.coeff r.right‖ ^ r.t)*R^i ≤
      (1-r.t)*wt R p r.left + r.t*wt R p r.right := by
  have h := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr r.hi) r.lo
    (pos hR p r.left) (pos hR p r.right) (by ring)
  refine Eq.trans_le ?_ h
  unfold wt
  rw [Real.mul_rpow (norm_nonneg _) (pow_nonneg hR.le _),
    Real.mul_rpow (norm_nonneg _) (pow_nonneg hR.le _),
    ← Real.rpow_natCast_mul hR.le,← Real.rpow_natCast_mul hR.le]
  rw [← Real.rpow_natCast,← index,Real.rpow_add hR]
  ring_nf

theorem test (rows : ℕ → Row)
    (valid : ∀ i ≤ n, (rows i).left ≤ n ∧ (rows i).right ≤ n ∧
      (1-(rows i).t)*(rows i).left + (rows i).t*(rows i).right = i)
    (bound : ∀ i ≤ n, ‖(q-p).coeff i‖ ≤ (rows i).cost *
      (‖p.coeff (rows i).left‖ ^ (1-(rows i).t) * ‖p.coeff (rows i).right‖ ^ (rows i).t))
    (price : ∀ i ≤ n, (rows i).cost ≤ ε)
    (load : ∀ j ≤ n, ∑ i ∈ range (n+1), (rows i).pay j ≤ ε) :
    Test n p q ε := by
  refine .transport (fun i => (rows i).pay) (fun _ _ => Row.positive ..) ?_ load ?_
  · intro i hi
    obtain ⟨l,r,_⟩ := valid i hi
    have h := (rows i).total l r (fun _ => 1)
    simp only [mul_one,sub_add_cancel] at h
    exact h.le.trans (price i hi)
  · intro R hR i hi
    obtain ⟨l,r,h⟩ := valid i hi
    rw [Row.total _ l r,wt]
    refine (mul_le_mul_of_nonneg_right (bound i hi) (pow_nonneg hR.le _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (geometric hR _ h) (rows i).nn

/-- The integer test obtained by powering the maximum component
to 32, before interpolation of the two floored heights. -/
lemma height {m : ℝ} {h : ℤ} (hm : 0 ≤ m) (hp : (2:ℝ)^h ≤ m^32) :
    (2:ℝ)^((h:ℝ)/32) ≤ m := by
  apply (pow_le_pow_iff_left₀ (by positivity) hm (by decide : (32:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num),show ((h:ℝ)/32)*(↑(32:ℕ):ℝ) = h by push_cast; ring,
    Real.rpow_intCast]
  exact hp

lemma chord {x y : ℝ} (r : Row) {l h b : ℝ}
    (hx : 2^l ≤ x) (hy : 2^h ≤ y) (hb : b ≤ (1-r.t)*l+r.t*h) :
    (2:ℝ)^b ≤ x^(1-r.t)*y^r.t := by
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hb).trans ?_
  rw [Real.rpow_add (by norm_num),mul_comm _ l,mul_comm _ h,
    Real.rpow_mul (by norm_num),Real.rpow_mul (by norm_num)]
  exact mul_le_mul (Real.rpow_le_rpow (by positivity) hx (sub_nonneg.mpr r.hi))
    (Real.rpow_le_rpow (by positivity) hy r.lo) (by positivity)
    (Real.rpow_nonneg ((by positivity : (0:ℝ) ≤ 2^l).trans hx) _)

lemma fractional {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) : (2:ℝ)^t ≤ 1+t := by
  have h := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hu) ht
    (show (0:ℝ) ≤ 1 by norm_num) (show (0:ℝ) ≤ 2 by norm_num) (by ring)
  rw [Real.one_rpow,one_mul] at h
  linarith

theorem charge {s : ℤ} {t : ℕ} (ht : t < 32) {q b c x : ℝ} (hq : 0 ≤ q)
    (hc : 0 ≤ c) (hx : (2:ℝ)^b ≤ x)
    (budget : q * (2:ℝ)^s * (1+(t:ℝ)/32) ≤ c) :
    q * (2:ℝ)^(b+s+(t:ℝ)/32) ≤ c*x := by
  have le : (t:ℝ)/32 ≤ 1 := by
    rw [div_le_iff₀ (by norm_num),one_mul]; exact_mod_cast ht.le
  rw [Real.rpow_add (by norm_num),Real.rpow_add (by norm_num),Real.rpow_intCast]
  refine le_trans ?_ (mul_le_mul budget hx (by positivity) hc)
  have h := mul_le_mul_of_nonneg_left (fractional (by positivity) le)
    (show 0 ≤ q * (2:ℝ)^s * 2^b by positivity)
  linarith

end CertifiedRoots.AllRoots.Anchor
