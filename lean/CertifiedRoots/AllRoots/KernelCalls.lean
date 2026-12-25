import CertifiedRoots.AllRoots.SingleWidths
import CertifiedRoots.AllRoots.GraeffeWidths
import CertifiedRoots.AllRoots.IntegerVisits

/-! Instantiate the width bounds at the actual calls in a traversal.
The single-step power is shared by all pairs in one merge level. -/
noncomputable section
namespace CertifiedRoots.AllRoots.IntegerProduct
open Polynomial Finset DyadicRecovery.Plan Grid Traversal
variable {a : Input} {g n : ℕ} {sel : Bool} {V : ℂ[X]} {j : Key} {s : State}

def SingleFits (a : Input) (r : Row) (x y : Bool) :=
  ∀ k < r.deg.size, let w := tree (line (delta x y)) (lifted r.deg r.poly) k
  block (2^k) w.1.coeff w.1.coeff * 2^(2^k:ℕ).size ≤ 5000*a.L ∧
  ∀ i, block (2^k) w.1.coeff (w.2 i).coeff * 2^(2^k:ℕ).size ≤ 5000*a.L

def Fits (a : Input) (g stop : ℕ) (sel : Bool) (n : ℕ) (s : State) (x y : Bool) :=
  if n+1 = s.due a g stop then
    let j := n+1-s.base
    let r := s.anchor
    if j = 1 ∧ s.base < Work.start a then SingleFits a r x y
    else
      block r.deg (Jump.left r.deg r.poly.coeff)
        (Jump.right r.deg j (numerator (s.deltaFrom n x y) j)) * 2^r.deg.size ≤ 24000*a.L ∧
      ∀ i ≤ r.deg, scale r.deg j i ≤ 2^(24000*a.L)
  else SingleFits a (s.short a g stop sel) x y

lemma fresh_displacement {stop : ℕ} (h : s.Valid a g stop sel V n j) (x y : Bool) :
    DyadicRecovery.components (s.deltaFrom n x y) ≤ (1-side (n+1-s.base))/64 := by
  refine (DyadicRecovery.components_add ..).trans ?_
  rw [DyadicRecovery.Shift.positive_scale (side_pos _).le,delta_size,
    show n+1-s.base = n-s.base+1 by have := h.before; omega,side_add]
  linarith [h.small]

theorem checked_move (hv : a.Valid g) (t : Tree a g sel V) (hj : j ∈ cells t.branch n)
    (step : t.branch n j) (x y : Bool) :
    Fits a g t.stop sel n (run a g t.stop sel V n j) x y := by
  rw [run_eq]
  let s := t.state n j
  change Fits a g t.stop sel n s x y
  have data : Integral s n := integral ..
  have hn : n < t.stop := step.2.1
  have valid : s.Valid a g t.stop sel V n j := t.valid hn.le hj
  have endBound := hn.le.trans t.limit
  have top := valid.before.trans endBound
  have inside : DyadicRecovery.components (center n j) ≤ 2 := by
    linarith [valid.inside,side_pos n]
  unfold Fits
  dsimp only
  split
  case isTrue refresh =>
    obtain ⟨c,full,_⟩ := valid.full
    split
    · have h := (full.valid 0 0).bounded hv full.chart full.center top
      exact fun _ hk => single_moduli hv data.anchor.1 data.anchor.2 h.1 (full.valid 0 0).cap x y hk
    rename_i no
    have span : n+1-s.base = s.span a g t.stop := by unfold State.due at refresh; omega
    have late : Work.start a ≤ s.base := by
      by_contra! early
      unfold State.span gap at span
      rw [ite_eq_left early] at span
      have := valid.before
      exact no ⟨by omega,early⟩
    have len : n+1-s.base ≤ Work.stride a g s.base := by
      rw [span,State.span,gap,ite_eq_right (not_lt.mpr late)]
      exact min_le_left ..
    exact full_jump_width full hv late top len (fresh_displacement valid x y)
  case isFalse =>
    have row := valid.post t.limit step.2.2.1
    have h := row.bounded hv t.chart inside endBound
    have st : Stored (s.short a g t.stop sel) := data.raw.short ..
    exact fun _ hk => single_moduli hv st.1 st.2 h.1 row.cap x y hk

theorem checked_square (hv : a.Valid g) (t : Tree a g sel V) (hj : j ∈ cells t.branch n)
    (hn : n < t.stop) (big : t.high n j) (i : ℕ) :
    let r := t.row n j
    let w := view sel r.poly
    let x := (normalized w).coeff
    let v := rows r.deg x i
    can_square r.deg x (Rounds.scale (w.coeff 0)*r.err) i →
      block r.deg v (opposite v)*2^r.deg.size ≤ 1500*a.L :=
  square_modulus hv (t.row_valid hn hj big).cap

end CertifiedRoots.AllRoots.IntegerProduct
