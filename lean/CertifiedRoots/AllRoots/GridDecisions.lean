import CertifiedRoots.AllRoots.Visits
import CertifiedRoots.AllRoots.GridGap

/-! Transfer of the small-mass and Graeffe decisions from the actual
integer row to the exact translated chart. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Grid
open Polynomial Finset DyadicRecovery DyadicRecovery.Shift DyadicRecovery.Plan Traversal
variable {a : Input} {g n stop k u f d : ℕ} {sel : Bool} {j : Key} {s : State}
    {V p : ℂ[X]} {r : Row}

lemma circle_mono (w : ℕ → ℂ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    circle d x w ≤ circle d y w := by
  unfold circle DyadicRecovery.Shift.mass
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy i) (components_nonneg (w i))

lemma reverse_circle (v w : ℕ → ℂ) :
    circle d 32 (fun i => v i-w i) = circle d 32 (fun i => w i-v i) := by
  unfold circle DyadicRecovery.Shift.mass
  apply sum_congr rfl
  intro i _
  simp only [←neg_sub (w i) (v i),components,Complex.neg_re,Complex.neg_im,abs_neg]

lemma base_decay (d m : ℕ) (hm : m ≤ d) : Work.decay m ≤ 20*d+200 := by
  unfold Work.decay; omega

namespace Row.Valid
variable (H : r.Valid sel p (a.degree g) (localUnit a g) n k u f)
include H

lemma cap : r.deg ≤ a.degree g := by have := H.width; have := H.length; omega

lemma mass_error :
    |circle (a.degree g) 1 (view sel r.poly).coeff - circle (a.degree g) 1 (view sel p).coeff|
      ≤ r.err := by
  have flip := H.approx.close
  have h := (circle_mono _ (by norm_num : (0:ℝ) ≤ 1) (by norm_num)).trans flip
  rw [reverse_circle] at flip
  have h' := (circle_mono _ (by norm_num : (0:ℝ) ≤ 1) (by norm_num)).trans flip
  rw [abs_le]
  constructor
  · linarith only [(DyadicRecovery.Shift.distance _ _ _ (by norm_num : (0:ℝ) ≤ 1)).trans
      (add_le_add le_rfl h')]
  · linarith only [(DyadicRecovery.Shift.distance _ _ _ (by norm_num : (0:ℝ) ≤ 1)).trans
      (add_le_add le_rfl h)]

lemma precise (hn : n ≤ extent a g) :
    (r.err:ℝ)*2^Work.decay r.deg ≤ threshold a g +
      circle (a.degree g) (1/64) (view sel p).coeff := by
  have hb := (budget_le hn f).trans (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_right₀ (by norm_num) (base_decay _ _ H.cap)))
  rw [←le_div_iff₀ (by positivity),add_div]
  exact (H.history.bound (view_degree sel H.degree)).trans (add_le_add hb le_rfl)

lemma relative (hn : n ≤ extent a g) :
    (r.err:ℝ)*2^Work.decay r.deg ≤ threshold a g +
      circle (a.degree g) 1 (view sel p).coeff :=
  (H.precise hn).trans (add_le_add le_rfl (circle_mono _ (by norm_num) (by norm_num)))

lemma reserve (hn : n ≤ extent a g) :
    16*(r.err:ℝ) ≤ threshold a g + circle (a.degree g) 1 (view sel p).coeff := by
  rw [mul_comm,show (16:ℝ) = 2^4 by norm_num]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by unfold Work.decay; omega : 4 ≤ Work.decay r.deg))
    (Nat.cast_nonneg _)).trans (H.relative hn)

lemma protected_disk (hn : n ≤ extent a g)
    (large : (threshold a g:ℝ) ≤ 2*circle (a.degree g) 1 (view sel p).coeff)
    (far : ∀ z ∈ Metric.ball (0:ℂ) 20, (view sel p).eval z ≠ 0) :
    ∀ z, (view sel r.poly).eval z = 0 → 16 ≤ ‖z‖ := by
  obtain ⟨I,loss,low,terms,he⟩ := H.history.current (view_degree sel H.degree)
  have flip := H.approx.close
  rw [reverse_circle] at flip
  have base : budget (a.degree g) (localUnit a g) n f ≤
      circle (a.degree g) 1 (view sel p).coeff / 2^(3*a.degree g+4) := by
    refine (budget_le hn _).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    refine (mul_le_mul_of_nonneg_right large (by positivity)).trans ?_
    rw [mul_comm (2:ℝ),mul_assoc,←pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega))
      (circle_nonneg _ (by norm_num) _)
  exact fun z hz => ((Work.protected_block I loss low terms he).2 _
    (view_degree sel H.degree) (view_degree sel (H.stored.trans H.cap)) flip base far z hz).le

lemma gap (hn : n ≤ extent a g) (hm : 1 ≤ r.deg)
    (large : (threshold a g:ℝ) ≤ 2*circle (a.degree g) 1 (view sel p).coeff) :
    (Screening.clear (view sel r.poly) r.deg r.err →
      ∀ z, (view sel p).eval z = 0 → 1 < ‖z‖) ∧
    ((∀ z ∈ Metric.ball (0:ℂ) 20, (view sel p).eval z ≠ 0) →
      Screening.clear (view sel r.poly) r.deg r.err) := by
  have deg := view_degree sel H.stored
  refine ⟨Screening.inner (view_degree sel H.degree) deg H.cap H.approx.close,
    fun far => Screening.outer hm deg H.cap (Nat.cast_nonneg _) ?_ (H.protected_disk hn large far)⟩
  linarith only [H.relative hn,H.reserve hn,large,(abs_le.mp H.mass_error).1]

end Row.Valid

def exactView (a : Input) (g : ℕ) (sel : Bool) (V : ℂ[X]) (n : ℕ) (j : Key) :=
  view sel (target V (fullBits a g) n (center n j))

lemma State.Valid.cutoff (H : s.Valid a g stop sel V n j) (hs : stop ≤ extent a g) :
    let T := circle (a.degree g) 1 (exactView a g sel V n j).coeff
    (¬s.high a g stop sel → T ≤ 2*threshold a g) ∧
    (s.high a g stop sel → (threshold a g:ℝ) ≤ 2*T) := by
  have hr := H.row.reserve (H.limit.trans hs)
  have mass := abs_le.mp H.row.mass_error
  have eq := Work.Sample.mass_eq (H.row.records (s.span a g stop))
  dsimp only [exactView]
  unfold State.high State.sample
  constructor
  · intro h
    have low := (Nat.cast_le (α:=ℝ)).mpr (le_of_not_gt h)
    linarith only [mass.1,hr,eq,low]
  · intro h
    have hi := (Nat.cast_le (α:=ℝ)).mpr h.le
    linarith only [mass.2,hr,eq,hi]

end CertifiedRoots.AllRoots.Grid
