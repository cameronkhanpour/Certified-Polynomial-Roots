import CertifiedRoots.AllRoots.GridCost
import CertifiedRoots.AllRoots.Budget

/-! Replace the geometric majorant in the word sum by charges
computed from the clipped probes of all four sweeps. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Grid
open Finset Polynomial DyadicRecovery.Plan Traversal
variable {a : Input} {g m : ℕ} {sel : Bool} {V : ℂ[X]}

structure Samples (a : Input) (g m : ℕ) (p : Work.Pass (a.degree g)) where
  data : ℕ → ℂ → Work.Sample
  bound : Work.shortWork a g m p data ≤ 75000 * Work.probes a g m p

def Tree.samples (t : Tree a g sel V) : Samples a g t.stop t.pass where
  data := t.sampleAt
  bound := by
    rw [Work.shortWork,Work.probes,mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_sum]
    apply sum_le_sum
    intro c hc
    obtain ⟨paid,fit⟩ := t.paid (mem_range.mp hi) hc
    have h := Work.single_probe t.pass (i+1) c _ paid fit
    rwa [Work.potential_eq,mul_add,mul_one,mul_sum] at h

abbrev Family (a : Input) (g m : ℕ)
    (p : Fin (a.charts g) → Work.Pass (a.degree g)) :=
  ∀ i, Samples a g m (p i)

structure Measured {a : Input} {g : ℕ} (s : Work.Sweeps a g) where
  select : ∀ b, Family a g (a.D g) (s.select b)
  count : ∀ b, Family a g (a.m g+7) (s.count b)

variable {p : Fin (a.charts g) → Work.Pass (a.degree g)} {s : Work.Sweeps a g}

def subtotal (v : Family a g m p) :=
  ((Work.radial a g + Work.angular a g : ℕ) : ℝ) +
    ∑ c, (Work.early a g (p c) + Work.jumpsWork a g m (p c) +
      Work.shortWork a g m (p c) (v c).data + 6*(Work.visits (p c).f m:ℝ))

lemma subtotal_bounds (v : Family a g m p) :
    Work.radial a g ≤ subtotal v ∧ subtotal v ≤ 75000*Work.sweep a g m p := by
  have base (c : Fin (a.charts g)) : 0 ≤ Work.early a g (p c) ∧
      0 ≤ Work.jumpsWork a g m (p c) := by
    constructor
    · exact sum_nonneg fun _ _ => by positivity
    · unfold Work.jumpsWork Work.charge
      exact sum_nonneg fun _ _ => by positivity
  constructor
  · rw [subtotal,Nat.cast_add]
    refine le_add_of_le_of_nonneg (by simp) (sum_nonneg fun c _ =>
      add_nonneg (add_nonneg (add_nonneg (base c).1 (base c).2) ?_) (by positivity))
    unfold Work.shortWork Work.Sample.cost
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  · rw [subtotal,Work.sweep,mul_add,mul_sum]
    refine add_le_add (le_mul_of_one_le_left (by positivity) (by norm_num)) ?_
    refine sum_le_sum fun c _ => ?_
    unfold Work.chart
    linarith only [(v c).bound,(base c).1,(base c).2,Nat.cast_nonneg (α:=ℝ) (Work.visits (p c).f m)]

def Measured.words (v : Measured s) :=
  ((a.n*a.n.size+a.n+g:ℕ):ℝ) + ∑ b, (subtotal (v.select b) + subtotal (v.count b))

lemma Measured.bounds (v : Measured s) :
    (a.n:ℝ)*a.n.size ≤ v.words ∧ v.words ≤ 75000*Work.words s := by
  constructor
  · rw [Measured.words,Nat.cast_add,Nat.cast_add,Nat.cast_mul]
    refine le_add_of_le_of_nonneg ((le_add_of_nonneg_right (Nat.cast_nonneg a.n)).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg g))) (sum_nonneg fun b _ => ?_)
    have he := Nat.cast_nonneg (α:=ℝ) (Work.radial a g)
    exact add_nonneg (he.trans (subtotal_bounds (v.select b)).1)
      (he.trans (subtotal_bounds (v.count b)).1)
  · rw [Measured.words,Work.words,mul_add,mul_sum]
    refine add_le_add (le_mul_of_one_le_left (by positivity) (by norm_num)) ?_
    refine sum_le_sum fun b _ => ?_
    rw [mul_add]
    exact add_le_add (subtotal_bounds (v.select b)).2 (subtotal_bounds (v.count b)).2

theorem Measured.radial_lower (v : Measured s) (hv : a.Valid g) (hs : a.span = a.L)
    (hn : 29*a.L < a.n) : a.n*(a.L:ℝ) ≤ 10*v.words := by
  have h : a.n*(a.L:ℝ) ≤ 10*(Work.radial a g:ℝ) := by
    exact_mod_cast (Work.radial_bounds hv hs).2 hn
  have ht := sum_le_sum (s:=univ) (fun b _ => add_le_add
    (subtotal_bounds (v.select b)).1 (subtotal_bounds (v.count b)).1)
  rw [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul] at ht
  push_cast at ht
  unfold Measured.words
  linarith [Nat.cast_nonneg (α:=ℝ) (Work.radial a g),Nat.cast_nonneg (α:=ℝ) (a.n*a.n.size+a.n+g)]

end CertifiedRoots.AllRoots.Grid
