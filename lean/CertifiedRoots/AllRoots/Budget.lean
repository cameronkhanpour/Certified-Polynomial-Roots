import CertifiedRoots.AllRoots.Levels

/-! Resource estimates for Theorem 4.1 and Appendix A.5.
The four sweeps use a geometric bound for the work of short probes.
`Measured.lean` relates this bound to the computed orders. All costs
refer to the mathematical model. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Work
open Finset DyadicRecovery.Plan Traversal
open scoped Classical
variable {a : Input} {g : ℕ}

/-- Two selections and both orientations of the count. -/
structure Sweeps (a : Input) (g : ℕ) where
  select : Bool → Fin (a.charts g) → Pass (a.degree g)
  count : Bool → Fin (a.charts g) → Pass (a.degree g)

def sweep (a : Input) (g m : ℕ) (b : Fin (a.charts g) → Pass (a.degree g)) :=
  ((radial a g + angular a g : ℕ) : ℝ) +
    ∑ c, (chart a g m (b c) + 6*(visits (b c).f m:ℝ))

def sweepConstant := 9000000007000 + 1392*chartConstant
def wordConstant := 4*sweepConstant+10

theorem sweep_le (hv : a.Valid g) (hs : a.span = a.L) {m : ℕ} (hm : m ≤ a.m g+7)
    (b : Fin (a.charts g) → Pass (a.degree g)) :
    sweep a g m b ≤ sweepConstant * (a.n * (a.L:ℝ)) := by
  have h := visits_all hv hs (fun c => (b c).f) hm (fun c => pass_level (b c))
  have hu : (∑ c, (visits (b c).f m:ℝ)) ≤ 1500000000000*(a.n*(a.L:ℝ)) := by
    exact_mod_cast h.1.trans h.2
  have hf : ((radial a g + angular a g:ℕ):ℝ) ≤ 6834*(a.n*(a.L:ℝ)) := by
    exact_mod_cast (show radial a g + angular a g ≤ 6834*(a.n*a.L) by
      have := (radial_bounds hv hs).1; have := angular_le hv hs; omega)
  have hc := sum_le_card_nsmul univ _ _ (fun c _ => chart_le hv hm (b c))
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul] at hc
  have hd : (a.charts g:ℝ)*a.degree g ≤ 1392*a.n := by exact_mod_cast degree_sum hv hs
  have hd' := mul_le_mul_of_nonneg_right hd
    (mul_nonneg chart_nonneg (Nat.cast_nonneg (α:=ℝ) a.L))
  rw [sweep,sum_add_distrib,← mul_sum,sweepConstant]
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) a.n) (Nat.cast_nonneg (α:=ℝ) a.L)]

def words (s : Sweeps a g) :=
  ((a.n*a.n.size + a.n + g:ℕ):ℝ) +
  ∑ b, (sweep a g (a.D g) (s.select b) + sweep a g (a.m g+7) (s.count b))

lemma words_le (hv : a.Valid g) (hs : a.span = a.L) (s : Sweeps a g) :
    words s ≤ wordConstant * (a.n * (a.L:ℝ)) := by
  have hv' := sum_le_card_nsmul (univ : Finset Bool) _ _ (fun b _ =>
    add_le_add (sweep_le hv hs (hv.selector.trans (by omega)) (s.select b))
      (sweep_le hv hs le_rfl (s.count b)))
  rw [card_univ,Fintype.card_bool,nsmul_eq_mul] at hv'
  push_cast at hv'
  have h : ((a.n*a.n.size + a.n + g:ℕ):ℝ) ≤ 10*(a.n*(a.L:ℝ)) := by
    have hn := a.positive
    exact_mod_cast (show a.n*a.n.size + a.n + g ≤ 10*(a.n*a.L) by
      have := Nat.mul_le_mul_left a.n (show a.n.size+1 ≤ a.L by unfold Input.L; omega)
      rw [Nat.mul_succ] at this
      have := hv.grid
      have := Nat.le_mul_of_pos_left a.L hn
      omega)
  unfold words wordConstant
  linarith

private lemma nonnegative (r d : ℝ) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    0 ≤ DyadicRecovery.Charge.weight r d := by
  unfold DyadicRecovery.Charge.weight; split
  · norm_num
  · exact le_min zero_le_one (by positivity)

lemma sweep_ge (m : ℕ) (b : Fin (a.charts g) → Pass (a.degree g)) :
    (radial a g:ℝ) ≤ sweep a g m b := by
  simp only [sweep,Nat.cast_add]
  refine le_add_of_le_of_nonneg (by simp) (sum_nonneg fun c _ => ?_)
  apply add_nonneg _ (by positivity)
  unfold chart early jumpsWork probes
  refine add_nonneg (add_nonneg (sum_nonneg fun _ _ => by positivity)
    (sum_nonneg fun _ _ => by unfold charge; positivity)) ?_
  refine sum_nonneg fun i _ => sum_nonneg fun _ _ =>
    add_nonneg (zero_le_one.trans (weight_one ..)) (sum_nonneg fun k _ =>
      mul_nonneg (zero_le_one.trans (weight_one ..))
        (nonnegative _ _ (mul_nonneg (by norm_num) (side_pos _).le) dist_nonneg))

theorem words_ge (hv : a.Valid g) (hs : a.span = a.L) (hn : 29*a.L < a.n)
    (s : Sweeps a g) : a.n*(a.L:ℝ) ≤ 10*words s := by
  have h : a.n*(a.L:ℝ) ≤ 10*(radial a g:ℝ) := by
    exact_mod_cast (radial_bounds hv hs).2 hn
  have ht := sum_le_sum (s:=univ) (fun b _ => add_le_add
    (sweep_ge (a.D g) (s.select b)) (sweep_ge (a.m g+7) (s.count b)))
  rw [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul] at ht
  push_cast at ht
  unfold words
  linarith [Nat.cast_nonneg (α:=ℝ) (radial a g),Nat.cast_nonneg (α:=ℝ) (a.n*a.n.size+a.n+g)]

/-- A per-unit budget L·G for indexed bit work, G = 1 for the fast
multiplication model. -/
def indexed (s : Sweeps a g) (G : ℝ) := words s * (a.L*G)

theorem indexed_le (hv : a.Valid g) (hs : a.span = a.L) (s : Sweeps a g)
    {G : ℝ} (hG : 1 ≤ G) :
    indexed s G ≤ wordConstant * (a.n*(a.L:ℝ)^2*G) := by
  exact (mul_le_mul_of_nonneg_right (words_le hv hs s)
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hG))).trans_eq (by ring)

end CertifiedRoots.AllRoots.Work
