import CertifiedRoots.BoundsLocalDisk
import Mathlib.Tactic

/-!
# From a final Newton residual and separated projections to both product inequalities
-/

noncomputable section
namespace CertifiedRoots.Bounds.Enclose
open Finset

open Polynomial Metric Shift CertifiedRoots.DyadicRecovery
variable {f : ℂ → ℂ} {x s b : ℂ} {B F R K D : ℝ}

/-- Second-order control on the full trial disk. -/
def Remainder (f : ℂ → ℂ) (x s b : ℂ) (R K : ℝ) :=
  ∀ y ∈ sphere (x-s) R, ‖f y - f x - b*(y-x)‖ ≤ K * ‖y-x‖^2

lemma estimate (hd : ‖s‖ ≤ D) (_hR : 0 < R)
    {y : ℂ} (hy : y ∈ sphere (x-s) R) :
    ‖y-x‖^2 ≤ 2*D^2+2*R^2 := by
  have he : ‖y-(x-s)‖ = R := mem_sphere_iff_norm.mp hy
  have hb : ‖y-x‖ ≤ R+D := by
    rw [← he]
    have hh : ‖x-s-x‖ = ‖s‖ := by rw [show x-s-x = -s by ring,norm_neg]
    exact (norm_sub_le_norm_sub_add_norm_sub y (x-s) x).trans
      (add_le_add le_rfl (hh.le.trans hd))
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans (by nlinarith [sq_nonneg (R-D)])

theorem disk (hr : 0 < R) (hd : ‖s‖ ≤ D) (hb : 0 < B) (hs : B/2 ≤ ‖b‖)
    (hk : 0 ≤ K) (hkr : 15*K*R ≤ B) (hres : ‖f x-b*s‖ ≤ F)
    (hcost : 3*(F+4*K*D^2) ≤ B*R) (herr : Remainder f x s b R K)
    (hf : DifferentiableOn ℂ f (closedBall (x-s) R)) :
    ∃ y ∈ closedBall (x-s) R, f y = 0 := by
  apply LocalDisk.contains (a := b) hr hf
  intro y hy
  have hu := (herr y hy).trans (mul_le_mul_of_nonneg_left (estimate hd hr hy) hk)
  rw [show f y-b*(y-(x-s)) = (f y-f x-b*(y-x))+(f x-b*s) by ring]
  refine (norm_add_le _ _).trans_lt ((add_le_add hu hres).trans_lt ?_)
  linarith [mul_le_mul_of_nonneg_right hkr hr.le, mul_le_mul_of_nonneg_right hs hr.le,
    mul_pos hb hr, mul_nonneg hk (sq_nonneg D)]



structure Trial where
  x : ℂ
  step : ℂ
  slope : ℂ
  val : ℂ → ℂ
  physical : ℂ → ℂ
  radius : ℝ
  size : ℝ
  residual : ℝ
  curvature : ℝ
  der : ℝ

def area (t : Trial) := closedBall (t.x-t.step) t.radius

structure Accepted (t : Trial) (p : ℂ[X]) (z : ℂ) (e : ℝ) : Prop where
  radius : 0 < t.radius
  step : ‖t.step‖ ≤ t.size
  der : 0 < t.der
  slope : t.der/2 ≤ ‖t.slope‖
  curve : 0 ≤ t.curvature
  guard : 15*t.curvature*t.radius ≤ t.der
  error : ‖t.val t.x - t.slope*t.step‖ ≤ t.residual
  total : 3*(t.residual+4*t.curvature*t.size^2) ≤ t.der*t.radius
  bound : Remainder t.val t.x t.step t.slope t.radius t.curvature
  diff : DifferentiableOn ℂ t.val (area t)
  root : ∀ y ∈ area t, t.val y = 0 → p.eval (t.physical y) = 0
  rounding : ∀ y ∈ area t, ‖z-t.physical y‖ ≤ e*‖t.physical y‖

variable {n : ℕ} {p : ℂ[X]} {z y : Fin n → ℂ} {e : Fin n → ℝ} {δ : ℝ}

lemma energy (hp : p ≠ 0) (hn : p.natDegree = n)
    (hne : ∀ i, y i ≠ 0) (hy : ∀ i, p.eval (y i) = 0) (hi : Function.Injective y)
    (h : ∀ i, ‖z i-y i‖ ≤ e i*‖y i‖) (hδ : 0 ≤ δ) (h1 : δ ≤ 1)
    (hc : 4*(n:ℝ)*(n+1)*(∑ i, e i^2) ≤ δ^2) :
    Accurate n p (row p.leadingCoeff z univ) δ := by
  let d := fun i => (z i-y i)/y i
  have he : RowEnergy.cost univ d ≤ ∑ i, e i^2 := by
    refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [show d i = (z i-y i)/y i from rfl,norm_div,div_le_iff₀ (norm_pos_iff.mpr (hne i))]
    exact h i
  have hr : (fun i => (1+d i)*y i) = z := by
    funext i
    unfold d
    rw [add_mul,one_mul,div_mul_cancel₀ _ (hne i)]
    ring
  have ha := RowEnergy.norms univ p.leadingCoeff y d hδ h1 (by
    rw [card_univ,Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans hc)
  dsimp only at ha
  rw [hr,card_univ,Fintype.card_fin,LocalDisk.product hp hn hy hi] at ha
  exact ⟨hδ,ha.1,ha.2⟩

theorem verified (t : Fin n → Trial) (hp : p ≠ 0) (hn : p.natDegree = n)
    (h0 : p.eval 0 ≠ 0) (ha : ∀ i, Accepted (t i) p (z i) (e i))
    (proj : ℂ → ℝ) (key : Fin n → ℝ) (g : ℝ)
    (hw : ∀ i, ∀ v ∈ area (t i), |proj ((t i).physical v)-key i| ≤ g/2)
    (hsep : ∀ i j, i ≠ j → g < |key i-key j|)
    (hδ : 0 ≤ δ) (h1 : δ ≤ 1) (hc : 4*(n:ℝ)*(n+1)*(∑ i, e i^2) ≤ δ^2) :
    Accurate n p (row p.leadingCoeff z univ) δ := by
  have hit (i) : ∃ v ∈ area (t i), (t i).val v = 0 := by
    have h := ha i
    exact disk h.radius h.step h.der h.slope h.curve h.guard h.error h.total h.bound h.diff
  choose v hv hz using hit
  let y := fun i => (t i).physical (v i)
  have hy (i) : p.eval (y i) = 0 := (ha i).root _ (hv i) (hz i)
  have hne (i) : y i ≠ 0 := fun h => h0 (h ▸ hy i)
  have hi : Function.Injective y := by
    intro i j he
    by_contra h
    have hu := abs_le.mp (hw i _ (hv i))
    have ht := abs_le.mp (hw j _ (hv j))
    unfold y at he
    rw [he] at hu
    exact (not_le_of_gt (hsep i j h)) (abs_le.mpr ⟨by linarith,by linarith⟩)
  exact energy hp hn hne hy hi (fun i => (ha i).rounding _ (hv i)) hδ h1 hc

end CertifiedRoots.Bounds.Enclose
