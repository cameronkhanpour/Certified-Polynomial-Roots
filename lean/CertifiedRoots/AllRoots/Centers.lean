import CertifiedRoots.AllRoots.Jumps
import CertifiedRoots.DyadicRecovery.Charge

/-! Packing for the short probes, at the actual centers of both
subdivision trees. The root index is a position in a list, so repeated
roots contribute with their multiplicities. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Work
open Finset Polynomial DyadicRecovery DyadicRecovery.Plan Traversal
open scoped Classical

structure Pass (d : ℕ) where
  p : ℂ[X]
  degree : p.natDegree ≤ d
  f : Branch
  splits : Splits f p

variable {a : Input} {g d : ℕ}

def selector (V : ℂ[X]) (hp : V.natDegree ≤ d) (hd : 1 ≤ d) (E B : ℕ) : Pass d :=
  ⟨derivative V,derivative_degree hp,splitSlope V d E B,slope_splits hd hp E B⟩

def counter {P : ℂ[X]} {f : Frame} (M : Model a g f P) : Pass (a.degree g) :=
  ⟨_,Graeffe.model_degree ..,splitValue M,value_splits M⟩

def centers (b : Pass d) (k : ℕ) := (cells b.f k).image (center k)
def radius (k : ℕ) := 128*side k
def zeros (b : Pass d) := b.p.roots.toList

lemma zeros_le (b : Pass d) : (zeros b).length ≤ d := by
  rw [zeros,Multiset.length_toList]; exact (card_roots' _).trans b.degree

lemma pass_level (b : Pass d) (k : ℕ) :
    Packing.Level d ((cells b.f k).filter (b.f k)) :=
  level_of_near b.degree b.f k (b.splits k)

lemma count_level (b : Pass d) (hd : 1 ≤ d) (k : ℕ) : (cells b.f k).card ≤ 2^25*d := by
  cases k with
  | zero => simp [cells]; omega
  | succ k =>
    have h := (children_count b.f k).trans (Packing.per_level hd (pass_level b k))
    omega

lemma near (b : Pass d) (i : ℕ) (c : ℂ) (hc : c ∈ centers b (i+1)) :
    ∃ j ∈ (univ : Finset (Fin (zeros b).length)),
      dist c ((zeros b).get j) ≤ 41*radius (i+1) := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
  rw [cells] at hj
  obtain ⟨k,hk,hy⟩ := mem_biUnion.mp hj
  obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp hy
  obtain ⟨nz,z,hz,h⟩ := b.splits i k (mem_filter.mp hk).2
  obtain ⟨j,eq⟩ := List.mem_iff_get.mp (show z ∈ zeros b by
    rw [zeros,Multiset.mem_toList]; exact (mem_roots nz).mpr hz)
  refine ⟨j,mem_univ _,?_⟩
  rw [eq,dist_comm,dist_eq_norm,next_center,sub_add_eq_sub_sub,radius,side_next]
  have ho : ‖Trace.offset (side i) x y‖ ≤ side i := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    cases x <;> cases y <;> simp [Trace.offset,abs_div,abs_of_pos (side_pos i)]
  exact (norm_sub_le ..).trans (by linarith [side_pos i])

private def window (x : ℝ) (N : ℕ) : Finset ℤ := Icc (⌊x⌋-N) (⌊x⌋+N)

private lemma slots (x : ℝ) (N : ℕ) : (window x N).card = 2*N+1 := by
  rw [window,Int.card_Icc]; omega

private lemma close {x c r : ℝ} {j : ℤ} {N : ℕ} (hr : 0 < r)
    (h : |x-(c+j*(4*r)/2)| ≤ (N:ℝ)*(2*r)) : j ∈ window ((x-c)/(2*r)) N := by
  have h' : |(x-c)/(2*r)-j| ≤ N := by
    rw [div_sub' (by positivity : 2*r ≠ 0),abs_div,abs_of_pos (by positivity : 0 < 2*r),
      div_le_iff₀ (by positivity)]
    convert h using 2; ring
  rw [window,mem_Icc]
  let z := (x-c)/(2*r)
  obtain ⟨l,u⟩ := abs_le.mp h'
  have hu : (⌊z⌋:ℝ) ≤ (j:ℝ)+N := by linarith [Int.floor_le z]
  have hl : (j:ℝ) < (⌊z⌋:ℝ)+N+1 := by linarith [Int.lt_floor_add_one z]
  have hu' : ⌊z⌋ ≤ j+N := by exact_mod_cast hu
  have hl' : j < ⌊z⌋+N+1 := by exact_mod_cast hl
  change ⌊z⌋-N ≤ j ∧ j ≤ ⌊z⌋+N
  omega

theorem disk_count (b : Pass d) (k : ℕ) (z : ℂ) (N : ℕ) :
    ((centers b k).filter fun c => dist c z ≤ (N:ℝ)*(2*side k)).card ≤ (2*N+1)^2 := by
  let W := window ((z.re-(Traversal.base k).re)/(2*side k)) N ×ˢ
    window ((z.im-(Traversal.base k).im)/(2*side k)) N
  suffices ((centers b k).filter fun c => dist c z ≤ (N:ℝ)*(2*side k)) ⊆
      W.image (center k) by
    exact (card_le_card this).trans (card_image_le.trans (by simp [W,slots,sq]))
  intro c hc
  obtain ⟨hc,h⟩ := mem_filter.mp hc
  obtain ⟨j,_,rfl⟩ := mem_image.mp hc
  rw [dist_comm,dist_eq_norm] at h
  exact mem_image.mpr ⟨j,mem_product.mpr
    ⟨close (side_pos k) ((Complex.abs_re_le_norm _).trans h),
     close (side_pos k) ((Complex.abs_im_le_norm _).trans h)⟩,rfl⟩

end CertifiedRoots.AllRoots.Work
