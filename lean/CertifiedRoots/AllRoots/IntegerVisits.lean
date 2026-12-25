import CertifiedRoots.AllRoots.SingleShift
import CertifiedRoots.AllRoots.IntegerProbe

/-! A second traversal that calls the signed transform for every
translation. The entrywise equivalence holds at every lattice key,
before imposing any screening or reachability condition. -/
noncomputable section
namespace CertifiedRoots.AllRoots.IntegerProduct
open Polynomial DyadicRecovery.Plan Grid Traversal
variable {a : Input} {g n stop : ℕ} {sel : Bool} {j : Key} {V : ℂ[X]}
    {r : Row} {s : State}

def Stored (r : Row) := Whole r.poly ∧ r.poly.natDegree ≤ r.deg

lemma stored_fresh (a : Input) (g n : ℕ) (p : ℂ[X]) : Stored (fresh a g n p) :=
  ⟨floor_whole _ _,DyadicRecovery.Graeffe.model_degree ..⟩

lemma Stored.short (h : Stored r) (sel : Bool) (d k u : ℕ) :
    Stored (r.probe sel d k u) := by
  unfold Row.probe
  dsimp only
  split
  · exact ⟨prefix_whole h.1 _,DyadicRecovery.Graeffe.model_degree ..⟩
  · exact h

structure Integral (s : State) (n : ℕ) : Prop where
  base : s.base ≤ n
  anchor : Stored s.anchor
  raw : Stored s.raw
  step : Exact (numerator s.offset (n-s.base))

lemma start_integral (a : Input) (g n : ℕ) (p : ℂ[X]) :
    Integral (State.start a g n (fresh a g n p)) n :=
  ⟨le_rfl,stored_fresh ..,stored_fresh ..,by simp [State.start,numerator,Exact.zero]⟩

lemma Integral.jump (h : Integral s n) (x y : Bool) :
    Exact (numerator (s.deltaFrom n x y) (n+1-s.base)) := by
  rw [show n+1-s.base = n-s.base+1 by have := h.base; omega]
  exact step_exact h.step x y

lemma Integral.next (h : Integral s n) (a : Input) (g stop : ℕ) (sel : Bool) (x y : Bool) :
    Integral (s.advance a g stop sel n x y) (n+1) := by
  simp only [State.advance]
  split
  · unfold refresh
    rw [show s.base+(n+1-s.base) = n+1 by have := h.base; omega]
    exact start_integral ..
  · exact ⟨h.base.trans (Nat.le_succ _),h.anchor,
      ⟨floor_whole _ _,DyadicRecovery.Graeffe.model_degree ..⟩,h.jump x y⟩

lemma integral (a : Input) (g stop : ℕ) (sel : Bool) (V : ℂ[X]) (n : ℕ) (j : Key) :
    Integral (visit a g stop sel V n j) n := by
  induction n generalizing j with
  | zero => exact start_integral ..
  | succ n ih => exact (ih (up j)).next ..

def Bounds (r : Row) (d : ℕ) := r.deg ≤ d ∧ 1 ≤ r.err

lemma fresh_bounds (a : Input) (g n : ℕ) (p : ℂ[X]) :
    Bounds (fresh a g n p) (a.degree g) := by
  unfold Bounds fresh
  dsimp only
  exact ⟨by have := len_bounds a g n; omega,Nat.mul_pos (Nat.succ_pos _) (room a g).pos⟩

lemma Bounds.short {d : ℕ} (h : Bounds r d) (sel : Bool) (k u : ℕ) :
    Bounds (r.probe sel d k u) d := by
  simp only [Row.probe]
  split
  case isTrue hi => exact ⟨hi.le.trans h.1,Nat.succ_pos _⟩
  case isFalse => exact h

lemma bounds (a : Input) (g stop : ℕ) (sel : Bool) (V : ℂ[X]) (n : ℕ) (j : Key) :
    Bounds (visit a g stop sel V n j).raw (a.degree g) := by
  induction n generalizing j with
  | zero => exact fresh_bounds ..
  | succ n ih =>
    simp only [visit,State.advance]
    split
    · exact fresh_bounds ..
    · let s := visit a g stop sel V n (up j)
      have h : Bounds (s.short a g stop sel) (a.degree g) := (ih (up j)).short ..
      exact ⟨h.1,h.2.trans (Nat.le_add_right ..)⟩

def fullShift (a : Input) (s : State) (j : ℕ) (z : ℂ) (m : ℕ) :=
  if j = 1 ∧ s.base < Work.start a then single s.anchor.poly s.anchor.deg z m
  else translate s.anchor.poly s.anchor.deg j z m

lemma fullShift_eq (a : Input) (h : Stored s.anchor) {j : ℕ} {z : ℂ}
    (hx : Exact (numerator z j)) (m : ℕ) :
    fullShift a s j z m = floorRow (DyadicRecovery.Screen.shifted s.anchor.poly z (side j)) m := by
  unfold fullShift
  split
  case isTrue e => rw [e.1] at hx ⊢; exact single_eq h.1 h.2 hx _
  case isFalse => exact translate_eq h.1 h.2 hx _

def advance (s : State) (a : Input) (g stop : ℕ) (sel : Bool) (n : ℕ) (x y : Bool) : State :=
  let z := s.deltaFrom n x y
  if n+1 = s.due a g stop then
    let m := Work.len a g (n+1)-1
    let p := fullShift a s (n+1-s.base) z m
    State.start a g (n+1) ⟨p,m,(n+1+1)*localUnit a g⟩
  else
    let v := s.raw.integerProbe sel (s.len a g) (s.span a g stop)
    let p := single v.poly v.deg (delta x y) v.deg
    ⟨s.base,s.anchor,z,⟨p,v.deg,v.err+localUnit a g⟩⟩

lemma advance_eq (h : Integral s n) (a : Input) (g stop : ℕ) (sel : Bool) (x y : Bool)
    (cap : Bounds s.raw (a.degree g)) :
    advance s a g stop sel n x y = s.advance a g stop sel n x y := by
  simp only [advance,State.advance]
  split
  · rw [fullShift_eq a h.anchor (h.jump x y)]
    unfold refresh
    rw [show s.base+(n+1-s.base) = n+1 by have := h.base; omega]
    rfl
  · have data : Stored (s.short a g stop sel) := h.raw.short ..
    rw [Row.integerProbe_eq h.raw.2 cap.1 cap.2]
    unfold State.short at data ⊢
    rw [single_eq data.1 data.2 (delta_exact x y)]
    rfl

def run (a : Input) (g stop : ℕ) (sel : Bool) (V : ℂ[X]) : ℕ → Key → State
  | 0,_ => State.start a g 0 (Grid.root a g V)
  | n+1,j => advance (run a g stop sel V n (up j)) a g stop sel n (bit j.1) (bit j.2)

theorem run_eq (a : Input) (g stop : ℕ) (sel : Bool) (V : ℂ[X]) (n : ℕ) (j : Key) :
    run a g stop sel V n j = visit a g stop sel V n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [run,ih,advance_eq (integral ..) _ _ _ _ _ _ (bounds ..)]
    rfl

end CertifiedRoots.AllRoots.IntegerProduct
