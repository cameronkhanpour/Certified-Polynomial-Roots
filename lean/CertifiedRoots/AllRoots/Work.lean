import CertifiedRoots.AllRoots.Counting
import CertifiedRoots.AllRoots.Schedule

/-! Counts for the full span. These are finite inequalities for the
computed plan, including the identity chart and both orientations. -/
namespace CertifiedRoots.AllRoots.Work
open Finset DyadicRecovery DyadicRecovery.Plan Traversal
variable {a : Input} {g : ℕ}

lemma large (hv : a.Valid g) (hs : a.span = a.L) (hd : a.degree g ≠ a.n) :
    2*a.L < a.n := by
  have h := hv.truncation.resolve_left hd
  have low : a.L ≤ a.G g := by
    unfold Input.G Input.m Input.J Input.high Input.L; omega
  have := (a.degree_bound g).2
  omega

lemma ring_size (hv : a.Valid g) (hs : a.span = a.L) (hd : a.degree g ≠ a.n) :
    boundary a.n a.L * a.L < 2*a.n :=
  width (by have := a.length_bound; omega) (large hv hs hd)

theorem degree_sum (hv : a.Valid g) (hs : a.span = a.L) :
    a.charts g * a.degree g ≤ 1392 * a.n := by
  have deg := (a.degree_bound g).2
  by_cases hd : a.degree g = a.n
  · simp [Input.charts,hd,hs]; omega
  have step := ring_size hv hs hd
  have slots : a.charts g ≤ 24*boundary a.n a.L := by
    simp [Input.charts,hd,hs,boundary]; omega
  exact (Nat.mul_le_mul slots hv.short).trans (by nlinarith)

lemma slots_le (a : Input) (g : ℕ) : a.charts g ≤ a.charts g * a.degree g :=
  Nat.le_mul_of_pos_right _ (a.degree_bound g).1

def last (a : Input) := max 1 ((a.n-1)/a.L).size
abbrev freq := Traversal.frequencies
def frequencies (a : Input) (g : ℕ) :=
  if a.degree g = a.n then a.n+1 else
    a.n+1 + ∑ j ∈ range (last a), (freq a g (2^(j+1))+1)

lemma dyadic_sum (k : ℕ) : (∑ j ∈ range k, 2^(j+1)) + 2 = 2*2^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,pow_succ]; omega

theorem frequencies_le (hv : a.Valid g) (hs : a.span = a.L) :
    frequencies a g ≤ 134*a.n := by
  have hn := a.positive
  have low := a.length_bound
  unfold frequencies
  split
  · omega
  next hd =>
    have step : 2^(last a)*a.L < 2*a.n := ring_size hv hs hd
    have h : ∀ j : ℕ, freq a g (2^(j+1))+1 ≤ 2^(j+1)*(33*a.L) := by
      intro j
      have lim : a.G g+a.τ+a.n.size+14+1 ≤ 33*a.L := by
        have := hv.model
        unfold Input.L at *; omega
      have := Nat.mul_le_mul_left (2^(j+1)) lim
      rw [Nat.mul_add _ _ 1,mul_one] at this
      have pos : 0 < 2^(j+1) := by positivity
      unfold freq Traversal.frequencies
      omega
    have sum := sum_le_sum (s:=range (last a)) (fun j _ => h j)
    rw [← sum_mul] at sum
    have h1 : (∑ j ∈ range (last a), 2^(j+1)) ≤ 2*2^(last a) := by
      have := dyadic_sum (last a); omega
    nlinarith [Nat.mul_le_mul_right (33*a.L) h1]

def radial (a : Input) (g : ℕ) :=
  if a.degree g = a.n then a.n+1 else
    updates a.n (boundaryDegree a g) + a.n+1 +
      ∑ j ∈ range (last a), (freq a g (2^(j+1))+1)*(a.degree g+1)

theorem radial_bounds (hv : a.Valid g) (hs : a.span = a.L) :
    radial a g ≤ 4050*(a.n*a.L) ∧
    (29*a.L < a.n → a.n*a.L ≤ 10*radial a g) := by
  have ht : a.n ≤ a.n*a.L := Nat.le_mul_of_pos_right _ (by have := a.length_bound; omega)
  have small := hv.short
  have hn := a.positive
  have hf := frequencies_le hv hs
  unfold frequencies at hf
  unfold radial
  split
  · next h => omega
  next neq =>
    rw [ite_eq_right_iff.mpr (fun h => (neq h).elim)] at hf
    have end_le : updates a.n (boundaryDegree a g) ≤ 29*(a.n*a.L) := by
      unfold boundaryDegree
      dsimp only
      have bound (cap : ℕ) (h : cap ≤ a.degree g) (tail : ℕ) :
          updates a.n (trim a.n (boundary a.n a.L) cap cap 1 tail) ≤ 29*(a.n*a.L) := by
        have hcut := (trim_cut (n:=a.n) (S:=boundary a.n a.L) (cap:=cap) (j:=1)
          le_rfl (Nat.add_comm 1 _) tail).1
        unfold updates
        refine (sum_le_card_nsmul _ _ (29*a.L) (fun _ _ =>
          (min_le_right ..).trans (hcut.trans (h.trans small)))).trans ?_
        rw [card_range,smul_eq_mul]; exact le_of_eq (by ring)
      exact bound _ (min_le_left ..) _
    rw [← sum_mul]
    constructor
    · have hdegree : a.degree g + 1 ≤ 30*a.L := by have := a.length_bound; omega
      have hsum : (∑ j ∈ range (last a), (freq a g (2^(j+1))+1)) ≤ 134*a.n := by omega
      nlinarith [Nat.mul_le_mul hsum hdegree]
    · intro h
      have := (boundary_work hv hs h).1
      omega

def angular (a : Input) (g : ℕ) :=
  a.charts g*(a.degree g+1)*(a.n.size+4)

theorem angular_le (hv : a.Valid g) (hs : a.span = a.L) :
    angular a g ≤ 2784*(a.n*a.L) := by
  have h : a.charts g*(a.degree g+1) ≤ 2784*a.n := by
    rw [Nat.mul_succ]
    have := degree_sum hv hs
    have := slots_le a g
    omega
  have ht : a.n.size+4 ≤ a.L := by unfold Input.L; omega
  exact (Nat.mul_le_mul h ht).trans_eq (by ring)

open scoped Classical

noncomputable def visits (f : Branch) (m : ℕ) := ∑ k ∈ range (m+1), (cells f k).card

theorem visits_le (hv : a.Valid g) (f : Branch) {m : ℕ} (hm : m ≤ a.m g+7)
    (h : ∀ k, Packing.Level (a.degree g) ((cells f k).filter (f k))) :
    visits f m ≤ 1+2^25*a.degree g*(a.m g+2) :=
  Packing.full_visits (a.degree_bound g).1 hv.start hm _ (by simp [cells])
    (fun k _ => ⟨_,h k,children_count f k⟩)

def visitCap (a : Input) (g : ℕ) := a.charts g * (1+2^25*a.degree g*(a.m g+2))

theorem visits_all (hv : a.Valid g) (hs : a.span = a.L)
    (f : Fin (a.charts g) → Branch) {m : ℕ} (hm : m ≤ a.m g+7)
    (h : ∀ c k, Packing.Level (a.degree g) ((cells (f c) k).filter (f c k))) :
    (∑ c, visits (f c) m) ≤ visitCap a g ∧ visitCap a g ≤ 1500000000000*(a.n*a.L) := by
  constructor
  · refine (sum_le_card_nsmul _ _ _ (fun c _ => visits_le hv (f c) hm (h c))).trans ?_
    simp [visitCap]
  · unfold visitCap
    have count := degree_sum hv hs
    have nch := (slots_le a g).trans count
    have ht : a.n ≤ a.n*a.L := Nat.le_mul_of_pos_right _ (by have := a.length_bound; omega)
    nlinarith [Nat.mul_le_mul count hv.depth]

end CertifiedRoots.AllRoots.Work
