import CertifiedRoots.AllRoots.GridSchedule

/-! A deterministic translation for each lattice address. Only addresses
whose ancestors passed the small-mass test can be visited. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Grid
open scoped Classical
open Finset Polynomial DyadicRecovery DyadicRecovery.Plan Traversal
variable {a : Input} {g stop n : ℕ} {sel : Bool} {V : ℂ[X]} {j : Key} {s : State}

def up (j : Key) : Key := (j.1/2,j.2/2)
def bit (i : ℤ) := decide (i%2 = 1)

lemma up_next (j : Key) (x y : Bool) : up (Traversal.next j x y) = j := by
  cases x <;> cases y <;> apply Prod.ext <;> simp [up,Traversal.next] <;> omega

lemma bit_step (i : ℤ) (x : Bool) : bit (2*i + (if x then 1 else 0)) = x := by
  cases x <;> simp [bit]

def visit (a : Input) (g stop : ℕ) (sel : Bool) (V : ℂ[X]) : ℕ → Key → State
  | 0,_ => State.start a g 0 (root a g V)
  | n+1,j => (visit a g stop sel V n (up j)).advance a g stop sel n (bit j.1) (bit j.2)

lemma visit_next (a : Input) (g stop : ℕ) (sel : Bool) (V : ℂ[X])
    (n : ℕ) (j : Key) (x y : Bool) :
    visit a g stop sel V (n+1) (Traversal.next j x y) =
      (visit a g stop sel V n j).advance a g stop sel n x y := by
  rw [visit,up_next]
  simp only [Traversal.next,bit_step]

def Live (a : Input) (g stop : ℕ) (sel : Bool) (V : ℂ[X]) (b : Branch) : Prop :=
  ∀ n j, b n j → (visit a g stop sel V n j).high a g stop sel

theorem visited (H : Chart a g V) (hs : stop ≤ extent a g)
    {b : Branch} (hb : Live a g stop sel V b) (hn : n ≤ stop) (hj : j ∈ cells b n) :
    (visit a g stop sel V n j).Valid a g stop sel V n j := by
  induction n generalizing j with
  | zero =>
    simp only [cells,mem_singleton] at hj
    subst j
    exact State.from_full (by rw [Traversal.start]; exact initial H sel)
      (by simp [components,side]) hn
  | succ n ih =>
    rw [cells] at hj
    obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
    obtain ⟨hi,step⟩ := mem_filter.mp hi
    obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp hj
    rw [visit_next]
    exact (ih (by omega) hi).advance hs hn (hb n i step) x y

lemma State.Valid.sample_bounds (H : s.Valid a g stop sel V n j) (hs : stop ≤ extent a g)
    (big : s.high a g stop sel) :
    let v := s.sample a g stop sel
    let p := view sel (target V (fullBits a g) n (center n j))
    v.fits (a.degree g) p ∧ v.E * 2^(v.q+1) ≤ v.S (a.degree g)+v.E := by
  have row := H.row
  have hp := view_degree sel row.degree
  have floor := (budget_le (H.limit.trans hs)
    ((s.due a g stop-n+1)*(s.len a g+2).size)).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr big.le) (by positivity))
  have limit : (s.sample a g stop sel).q ≤ s.raw.deg := min_le_left ..
  have width : s.raw.deg ≤ a.degree g := by have := row.width; have := row.length; omega
  have recs := row.records (s.span a g stop)
  obtain ⟨_,le,h⟩ := Work.probe_ready recs row.approx limit width floor (row.history.bound hp)
  exact ⟨Work.Sample.stored recs row.approx le,h⟩

/-- Only long blocks incur a separate short-probe charge.
The early one-level translations belong to the full-level sum. -/
def State.billed (s : State) (a : Input) (g stop : ℕ) (sel : Bool) (n : ℕ) :=
  let v := s.sample a g stop sel
  if Work.start a ≤ s.base ∧ n < stop ∧ threshold a g < v.S (a.degree g) then v
  else {v with q := 0}

lemma target_project (V : ℂ[X]) (sel : Bool) (B n : ℕ) (c : ℂ) :
    ∃ z, view sel (target V B n c) = Work.shift (view sel V) c (Work.radius n) z := by
  cases sel
  · exact ⟨2^B,rfl⟩
  · refine ⟨2^B*↑(128*side n:ℝ),?_⟩
    simp only [target,view,ite_true,Work.shift,Work.radius,Screen.shifted,derivative_mul,
      derivative_C,zero_mul,zero_add,derivative_comp,derivative_add,derivative_X,mul_one,map_mul]
    ring

theorem State.Valid.paid (H : s.Valid a g stop sel V n j) (hs : stop ≤ extent a g) :
    let v := s.billed a g stop sel n
    v.used a g (a.degree g) n ∧
      (v.q ≠ 0 → ∃ z, v.fits (a.degree g)
        (Work.shift (view sel V) (center n j) (Work.radius n) z)) := by
  simp only [State.billed]
  split
  case isFalse => exact ⟨Or.inl rfl,fun h => False.elim (h rfl)⟩
  case isTrue h =>
    have eq : s.span a g stop ≤ Work.stride a g s.base := by
      unfold State.span gap
      rw [ite_eq_right (not_lt.mpr h.1)]
      exact min_le_left ..
    have after := H.after
    unfold State.due at after
    refine ⟨Or.inr ⟨s.base,(Work.start_bound a).1.trans_le h.1,H.before,by omega,
      eq.trans (min_le_right ..),min_le_right ..⟩,?_⟩
    intro _
    obtain ⟨z,hz⟩ := target_project V sel (fullBits a g) n (center n j)
    exact ⟨z,hz ▸ (H.sample_bounds hs h.2.2).1⟩

end CertifiedRoots.AllRoots.Grid
