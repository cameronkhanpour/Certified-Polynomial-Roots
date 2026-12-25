import CertifiedRoots.AllRoots.Exclusion
import CertifiedRoots.DyadicRecovery.Selection
import CertifiedRoots.AllRoots.Precision

/-! Dyadic squares and finite levels. The same lattice serves the
selector on the derivative and the count on the polynomial. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Traversal
open Finset Polynomial DyadicRecovery DyadicRecovery.Trace DyadicRecovery.Screen DyadicRecovery.Packing
open scoped Classical

abbrev Key := ℤ × ℤ

def side (k : ℕ) := 1/(2:ℝ)^k
def base (k : ℕ) : ℂ := ⟨side k-1,side k-1⟩
def center (k : ℕ) (j : Key) := lattice (base k) (4 * side k) j
def next (j : Key) (x y : Bool) : Key :=
  (2*j.1 + (if x then 1 else 0), 2*j.2 + (if y then 1 else 0))

lemma side_pos (k : ℕ) : 0 < side k := by unfold side; positivity
lemma side_le (k : ℕ) : side k ≤ 1 :=
  div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
lemma side_next (k : ℕ) : side (k+1) = side k / 2 := by unfold side; rw [pow_succ]; field_simp

@[simp] lemma start : center 0 (0,0) = 0 := by apply Complex.ext <;> simp [center,lattice,base,side]

lemma next_center (k : ℕ) (j : Key) (x y : Bool) :
    center (k+1) (next j x y) = center k j + offset (side k) x y := by
  apply Complex.ext <;> simp [center,lattice,next,base,offset,side_next] <;> split <;> ring

abbrev Branch := ℕ → Key → Prop

def kids (j : Key) : Finset Key := univ.image (fun b : Bool × Bool => next j b.1 b.2)
def cells (f : Branch) : ℕ → Finset Key
  | 0 => {(0,0)}
  | k+1 => ((cells f k).filter (f k)).biUnion kids

lemma descend {f : Branch} {k : ℕ} {j : Key} (hj : j ∈ cells f k) (h : f k j)
    (x y : Bool) : next j x y ∈ cells f (k+1) :=
  mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,h⟩,mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩⟩

theorem children_count (f : Branch) (k : ℕ) :
    (cells f (k+1)).card ≤ 4*((cells f k).filter (f k)).card := by
  rw [cells,mul_comm]
  refine card_biUnion_le_card_mul _ _ _ fun j _ => ?_
  exact card_image_le.trans (by simp)

theorem level_of_near {p : ℂ[X]} {d : ℕ} (hp : p.natDegree ≤ d)
    (f : Branch) (k : ℕ) (h : ∀ j, f k j → p ≠ 0 ∧
      ∃ z, p.eval z = 0 ∧ ‖z-center k j‖ ≤ 640*(4*side k)) :
    Level d ((cells f k).filter (f k)) := by
  right
  refine ⟨p.roots.toFinset,∅,base k,4*side k,
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _ |>.trans hp),
    by simp,mul_pos (by norm_num) (side_pos k),?_⟩
  intro j hj
  obtain ⟨nz,z,hz,near⟩ := h j (mem_filter.mp hj).2
  exact Or.inr ⟨z,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr hz),near⟩

def localPoly (V : ℂ[X]) (k : ℕ) (j : Key) := shifted V (center k j) (128*side k)

def splitSlope (V : ℂ[X]) (d E B : ℕ) : Branch := fun k j =>
  2*side E < score (localPoly V k j) d B ∧ ¬clear (derivative (localPoly V k j)) d

variable {d E : ℕ} {V : ℂ[X]}

def Splits (f : Branch) (p : ℂ[X]) := ∀ k j, f k j → p ≠ 0 ∧
  ∃ z, p.eval z = 0 ∧ ‖z-center k j‖ ≤ 640*(4*side k)

theorem slope_splits (hd : 1 ≤ d) (hp : V.natDegree ≤ d) (E B : ℕ) :
    Splits (splitSlope V d E B) (derivative V) := by
  intro k j h
  refine ⟨?_,split_near hp hd (side_pos k) h.2⟩
  intro zero
  have eq : derivative (localPoly V k j) = 0 := by
    simp [localPoly,shifted,derivative_comp,zero]
  have high := h.1
  simp [score,eq,components] at high
  linarith [side_pos E]

theorem slope_level (hd : 1 ≤ d) (hp : V.natDegree ≤ d) (E B k : ℕ) :
    Level d ((cells (splitSlope V d E B) k).filter (splitSlope V d E B k)) :=
  level_of_near (derivative_degree hp) _ k (slope_splits hd hp E B k)

def marks (p : ℂ[X]) (d E B : ℕ) : Finset ℤ :=
  let k := ⌊-(p.coeff 0).re / side E⌋
  if score p d B ≤ 2*side E then Icc (k-2) (k+2) else ∅

lemma marks_card (p : ℂ[X]) (d E B : ℕ) : (marks p d E B).card ≤ 5 := by
  unfold marks
  dsimp only
  split
  · rw [Int.card_Icc]; omega
  · simp

def blocked (V : ℂ[X]) (d E B D : ℕ) : Finset ℤ :=
  (range (D+1)).biUnion fun k =>
    (cells (splitSlope V d E B) k).biUnion fun j => marks (localPoly V k j) d E B

lemma blocked_card (V : ℂ[X]) (d E B D : ℕ) :
    (blocked V d E B D).card ≤ 5 * ∑ k ∈ range (D+1), (cells (splitSlope V d E B) k).card := by
  unfold blocked
  rw [mul_sum]
  refine (card_biUnion_le).trans (sum_le_sum fun k _ => ?_)
  rw [mul_comm]
  exact card_biUnion_le_card_mul _ _ _ (fun j _ => marks_card ..)

end CertifiedRoots.AllRoots.Traversal
