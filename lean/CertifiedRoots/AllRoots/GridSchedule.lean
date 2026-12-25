import CertifiedRoots.AllRoots.Refresh

/-! The scheduled translation state for a square. The full ancestor
and the last probe are kept separately, even when the ancestor itself
was shortened immediately after refresh. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Grid
open Polynomial DyadicRecovery DyadicRecovery.Plan Traversal
variable {a : Input} {g stop n : ℕ} {sel : Bool} {V : ℂ[X]} {j : Key}

def gap (a : Input) (g stop b : ℕ) :=
  min (if b < Work.start a then 1 else Work.stride a g b) (stop-b)

lemma gap_bounds (a : Input) (g : ℕ) {b stop : ℕ} (hb : b ≤ stop) :
    b+gap a g stop b ≤ stop ∧ (b < stop → 0 < gap a g stop b) := by
  unfold gap
  constructor
  · omega
  intro h
  apply lt_min _ (by omega)
  split
  · decide
  · have := Work.start_bound a
    exact lt_min (by omega) (pow_pos (Work.h_pos ..) _)

def delta (x y : Bool) : ℂ := Trace.offset (1/128) x y

lemma delta_size (x y : Bool) : components (delta x y) = (1-side 1)/64 := by
  cases x <;> cases y <;> norm_num [components,delta,Trace.offset,side]

lemma child_center (n : ℕ) (j : Key) (x y : Bool) :
    center (n+1) (Traversal.next j x y) =
      center n j + (↑(128*side n:ℝ):ℂ)*delta x y := by
  rw [next_center]
  congr 1
  apply Complex.ext <;> simp [delta,Trace.offset] <;> split <;> ring

lemma child_inside (hc : components (center n j) ≤ 2*(1-side n)) (x y : Bool) :
    components (center (n+1) (Traversal.next j x y)) ≤ 2*(1-side (n+1)) := by
  rw [next_center,side_next]
  refine (components_add ..).trans ?_
  have h : components (Trace.offset (side n) x y) = side n := by
    cases x <;> cases y <;>
      simp [Trace.offset,components,abs_div,abs_of_pos (side_pos n)]
  linarith

structure State where
  base : ℕ
  anchor : Row
  offset : ℂ
  raw : Row

namespace State
variable {s : State}

def start (_a : Input) (_g n : ℕ) (r : Row) : State := ⟨n,r,0,r⟩
def len (s : State) (a : Input) (g : ℕ) := Work.len a g s.base
def span (s : State) (a : Input) (g stop : ℕ) := gap a g stop s.base
def due (s : State) (a : Input) (g stop : ℕ) := s.base+s.span a g stop
def sample (s : State) (a : Input) (g stop : ℕ) (sel : Bool) :=
  s.raw.sample sel (a.degree g) (s.len a g) (s.span a g stop)
def high (s : State) (a : Input) (g stop : ℕ) (sel : Bool) :=
  threshold a g < (s.sample a g stop sel).S (a.degree g)
def short (s : State) (a : Input) (g stop : ℕ) (sel : Bool) :=
  s.raw.probe sel (a.degree g) (s.len a g) (s.span a g stop)
def deltaFrom (s : State) (n : ℕ) (x y : Bool) :=
  s.offset + (side (n-s.base):ℂ)*delta x y

def advance (s : State) (a : Input) (g stop : ℕ) (sel : Bool) (n : ℕ) (x y : Bool) :=
  let z := s.deltaFrom n x y
  if n+1 = s.due a g stop then
    start a g (n+1) (refresh a g s.base s.anchor z (n+1-s.base))
  else
    ⟨s.base,s.anchor,z,(s.short a g stop sel).move (localUnit a g) (delta x y)⟩

structure Valid (s : State) (a : Input) (g stop : ℕ) (sel : Bool) (V : ℂ[X]) (n : ℕ) (j : Key) :
    Prop where
  inside : components (center n j) ≤ 2*(1-side n)
  before : s.base ≤ n
  limit : n ≤ stop
  after : n ≤ s.due a g stop
  next : n < stop → n < s.due a g stop
  full : ∃ c, Full a g sel V s.base c s.anchor ∧
    center n j = c + (↑(128*side s.base:ℝ):ℂ)*s.offset
  small : components s.offset ≤ (1-side (n-s.base))/64
  row : s.raw.Valid sel (target V (fullBits a g) n (center n j)) (a.degree g) (localUnit a g)
    n (s.len a g) (s.due a g stop-n) ((s.due a g stop-n+1)*(s.len a g+2).size)

lemma from_full {r : Row} (H : Full a g sel V n (center n j) r)
    (hc : components (center n j) ≤ 2*(1-side n)) (hn : n ≤ stop) :
    (start a g n r).Valid a g stop sel V n j := by
  have bounds := gap_bounds a g hn
  refine ⟨hc,le_rfl,hn,Nat.le_add_right ..,fun h => Nat.lt_add_of_pos_right (bounds.2 h),
    ⟨_,H,by simp [start]⟩,by simp [start,components,side],H.valid _ _⟩

lemma Valid.post (H : s.Valid a g stop sel V n j) (hs : stop ≤ extent a g)
    (big : s.high a g stop sel) :
    (s.short a g stop sel).Valid sel (target V (fullBits a g) n (center n j))
      (a.degree g) (localUnit a g) n (s.len a g)
      (s.due a g stop-n) ((s.due a g stop-n)*(s.len a g+2).size) := by
  exact H.row.probe (by unfold due; have := H.before; omega)
    ((budget_le (H.limit.trans hs) _).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr big.le) (by positivity)))

lemma Valid.advance (H : s.Valid a g stop sel V n j) (hs : stop ≤ extent a g)
    (hn : n < stop) (big : s.high a g stop sel) (x y : Bool) :
    (s.advance a g stop sel n x y).Valid a g stop sel V (n+1) (Traversal.next j x y) := by
  have before := H.before
  have later := H.next hn
  have inside := child_inside H.inside x y
  obtain ⟨c,full,center_eq⟩ := H.full
  have jump : s.base+(n+1-s.base) = n+1 := by omega
  have z : center (n+1) (Traversal.next j x y) =
      c+(↑(128*side s.base:ℝ):ℂ)*s.deltaFrom n x y := by
    rw [child_center,center_eq,deltaFrom,show side n = side s.base * side (n-s.base) by
      rw [←side_add,Nat.add_sub_of_le before]]
    push_cast
    ring
  have small : components (s.deltaFrom n x y) ≤ (1-side (n+1-s.base))/64 := by
    refine (components_add ..).trans ?_
    rw [Shift.positive_scale (side_pos _).le,delta_size,show n+1-s.base = n-s.base+1 by omega,
      side_add]
    linarith [H.small]
  unfold State.advance
  dsimp only
  split
  · have bound : components (center (n+1) (Traversal.next j x y)) ≤ 2 := by
      linarith [side_pos (n+1)]
    rw [z] at bound
    have h := full.refresh (by omega : 0 < n+1-s.base) small bound
    rw [jump,←z] at h
    exact from_full h inside hn
  · have hh := (H.post hs big)
    have tie : s.due a g stop-n = s.due a g stop-(n+1)+1 := by omega
    rw [tie] at hh
    have m := hh.move (room a g) (delta_size x y).le
    rw [target_shift,←child_center] at m
    refine ⟨inside,by dsimp; omega,hn,?_,?_,⟨_,full,z⟩,small,m⟩
    · exact later
    · intro _
      change n+1 < s.due a g stop
      omega

end State
end CertifiedRoots.AllRoots.Grid
