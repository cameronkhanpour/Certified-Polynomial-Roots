import CertifiedRoots.DyadicRecovery
import CertifiedRoots.DyadicRecovery.Packing

/-!
# The actual grid iteration

The degree, local slope loss and packing cost change together in this
loop. In particular the degree may reach n on a later iteration. We
prove termination using the recomputed cost. Neither monotonicity of
the cost nor a hypothesis that the final grid has space is needed.
-/

namespace CertifiedRoots.DyadicRecovery.Plan

open Finset Packing

structure Input where
  n : ℕ
  b : ℕ
  τ : ℕ
  span : ℕ
  positive : 0 < n
  bits : 1 ≤ b
  spread : 3 ≤ τ
  length : 1 ≤ span ∧ span ≤ b+τ+n.size+16

namespace Input
variable (a : Input)

def L : ℕ := a.b+a.τ+a.n.size+16
def maxGrid : ℕ := a.n.size+32+5*a.L.size
def cutoff (g : ℕ) : ℕ :=
  let C₀ := a.τ+3*a.n.size+a.span+6
  let A := a.τ+a.n.size+2
  let X := base a.L g C₀ A + a.τ+a.n.size+2*a.span+16
  (12*X+10)/11

def degree (g : ℕ) : ℕ :=
  if a.span = a.L ∧ a.n ≤ min 1024 (29*a.L) then a.n else min a.n (a.cutoff g)

def C (g : ℕ) : ℕ :=
  if a.degree g = a.n ∧ a.span = a.L then a.τ+3*a.n.size+6
  else a.τ+3*a.n.size+a.span+6

def charts (g : ℕ) : ℕ :=
  if a.degree g = a.n ∧ a.span = a.L then 1 else
    8*(3*2^max 1 ((a.n-1)/a.span).size-2)

def loss (g : ℕ) : ℕ := (a.degree g + 15)/16
def high (g : ℕ) : ℕ := a.b+3+g+a.loss g+9+a.τ+a.n.size+6+g
def J (g : ℕ) : ℕ := a.high g+a.loss g+9
def m (g : ℕ) : ℕ := a.J g+a.C g+16+(a.τ+a.n.size+2)+8
def G (g : ℕ) : ℕ := a.m g+a.J g+20
def D (g : ℕ) : ℕ := a.high g+a.C g+(a.degree g).size+12
def maxSize (g : ℕ) : ℕ := max (a.degree g) (max (a.D g) (a.m g+2))
def precision (g : ℕ) : ℕ :=
  a.G g+a.n.size+18+(a.degree g+3)/4+16*(a.maxSize g).size+64

def blocked (g : ℕ) : ℕ := 5*a.charts g*(1+2^25*a.degree g*max (a.D g) (a.m g+2))
def needed (g : ℕ) : ℕ := 1+(a.blocked g).size

lemma size_positive : 1 ≤ a.n.size := by
  have := a.positive
  exact Nat.lt_size.mpr (by norm_num; omega)

lemma length_bound : 21 ≤ a.L := by
  unfold L
  have := a.bits
  have := a.spread
  have := a.size_positive
  omega

lemma chart_count' (g : ℕ) : a.charts g ≤ 48*a.n := by
  unfold charts
  split
  · have := a.positive; omega
  · exact chart_count a.positive

lemma degree_bound (g : ℕ) : 1 ≤ a.degree g ∧ a.degree g ≤ a.n := by
  have := a.positive
  have hp : 1 ≤ a.cutoff g := by
    simp only [cutoff]
    omega
  unfold degree
  split <;> omega

/-- Thresholds valid at every step, including the last. -/
structure Valid (g : ℕ) : Prop where
  grid : g ≤ 4*a.L
  short : a.degree g ≤ 29*a.L
  selector : a.D g ≤ a.m g+2
  depth : a.m g+2 ≤ 31*a.L
  start : 17 ≤ a.m g
  model : a.G g ≤ 31*a.L
  precision : a.precision g < 65*a.L
  truncation : a.degree g = a.n ∨ 6*(a.G g+a.τ+a.n.size+2*a.span+12) ≤ 7*a.degree g

lemma valid {g : ℕ} (hg : g ≤ a.maxGrid) : a.Valid g := by
  have hd : a.degree g = min a.n (a.cutoff g) ∨
      (a.degree g = a.n ∧ a.n ≤ 29*a.L) := by
    unfold degree
    split
    · next h => exact Or.inr ⟨rfl,h.2.trans (min_le_right _ _)⟩
    · exact Or.inl rfl
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ :=
    budget (n:=a.n) (g:=g) (d:=a.degree g) a.bits a.spread a.size_positive a.length.2 hg hd
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩

theorem next_bound {g : ℕ} (hg : g ≤ a.maxGrid) : a.needed g ≤ a.maxGrid := by
  have v := a.valid hg
  have cap : a.blocked g < 2^(a.maxGrid-1) := grid_capacity a.positive
    (Nat.lt_size_self a.n) a.length_bound v.short
    (max_le (v.selector.trans v.depth) v.depth) (a.chart_count' g)
  have hs := Nat.size_le.mpr cap
  have hp : 0 < a.maxGrid := by unfold maxGrid; omega
  unfold needed
  omega

/-- Trace of the grid program. Both arithmetic assertions in the
body of the loop are checked in Valid and next_bound. -/
inductive Run : ℕ → ℕ → Prop where
  | done {g} (hv : a.Valid g) (h : a.needed g ≤ g) : Run g g
  | step {g f} (hv : a.Valid g) (h : g < a.needed g)
      (bound : a.needed g ≤ a.maxGrid) (next : Run (a.needed g) f) : Run g f

theorem terminate {g : ℕ} (hg : g ≤ a.maxGrid) :
    ∃ f, a.Run g f ∧ g ≤ f ∧ f ≤ a.maxGrid ∧ a.Valid f ∧ a.needed f ≤ f := by
  by_cases h : a.needed g ≤ g
  · exact ⟨g,.done (a.valid hg) h,le_rfl,hg,a.valid hg,h⟩
  · have hs := a.next_bound hg
    obtain ⟨f,run,hf,rest⟩ := terminate hs
    exact ⟨f,.step (a.valid hg) (by omega) hs run,by omega,rest⟩
termination_by a.maxGrid - g
decreasing_by omega

theorem plan :
    ∃ g, a.Run (a.n.size+1) g ∧ 0 < g ∧ g ≤ a.maxGrid ∧ a.Valid g ∧
      5*a.charts g*(1+2^25*a.degree g*(a.m g+2)) < 2^(g-1) := by
  obtain ⟨g,tr,hg,lim,v,done⟩ := a.terminate (g:=a.n.size+1) (by unfold maxGrid; omega)
  have hp : (a.blocked g).size ≤ g-1 := by unfold needed at done; omega
  have hc := Nat.size_le.mp hp
  unfold blocked at hc
  rw [max_eq_right v.selector] at hc
  exact ⟨g,tr,by omega,lim,v,hc⟩

/-- Provide the two searches with the same computed grid. Their
split witnesses and marked sets may differ. -/
theorem both :
    ∃ g, a.Run (a.n.size+1) g ∧ a.Valid g ∧
    ∀ (D : ℕ) (_ : D ≤ a.m g+7)
      (V : Fin (a.charts g) → ℕ → ℕ) (marked : Fin (a.charts g) → Finset ℤ),
      (∀ c, V c 0 ≤ 1) →
      (∀ c i, i < D → ∃ s, Level (a.degree g) s ∧ V c (i+1) ≤ 4*s.card) →
      (∀ c, (marked c).card ≤ 5*∑ i ∈ range (D+1), V c i) →
      ∃ j : ℤ, 2^(g-1) < j ∧ j ≤ 2^g ∧ j ∉ Finset.univ.biUnion marked := by
  obtain ⟨g,tr,hg,_,v,cap⟩ := a.plan
  exact ⟨g,tr,v,fun _ hd => available (a.degree_bound g).1 hg v.start hd cap⟩

end Input
end CertifiedRoots.DyadicRecovery.Plan
