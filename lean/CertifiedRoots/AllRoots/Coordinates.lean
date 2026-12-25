import CertifiedRoots.AllRoots.Counting
import CertifiedRoots.AllRoots.Encoding

/-! Row bounds before and after the shifts, and actual coordinate
conversion of a terminal disk. The same mesh is used by both passes. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Traversal
open Polynomial Finset DyadicRecovery DyadicRecovery.Endpoint DyadicRecovery.Oriented DyadicRecovery.Conversion
open DyadicRecovery.Boxes (Entry)
variable {a : Plan.Input} {g : ℕ} {i j : ℤ} {p : ℂ[X]}

lemma scaled_bound (ha : Spread a p) (b : Bool) {s t : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (k : ℕ) (hk : k ≤ a.n) : ‖row p a.n s t b k‖ ≤ 2^a.τ := by
  have h : shift a.n s t (index b a.n k) ∈ Set.Icc (0:ℝ) 1 := by
    unfold shift
    split
    · exact hs
    · split
      · exact ht
      · exact ⟨le_rfl,zero_le_one⟩
  obtain ⟨lo,hi⟩ := h
  have hidx : index b a.n k ≤ a.n := by unfold index; split <;> omega
  rw [row,scaled,mul_div_assoc,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
  exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans (ha b _ hidx)

lemma delta_unit (a : Plan.Input) (hi : valid g i) (b : Bool) :
    delta a g b i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(interval a hi b).1,(interval a hi b).2.trans
    (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))⟩

def finalRow (a : Plan.Input) (g : ℕ) (p : ℂ[X]) (i j : ℤ) (b : Bool) :=
  row p a.n (delta a g false i) (delta a g true j) b

def oriented (a : Plan.Input) (g : ℕ) (p : ℂ[X]) (i j : ℤ) (b : Bool) :=
  model (finalRow a g p i j b) a.n

lemma endpoint_nz (h0 : p.coeff 0 ≠ 0) (hn : p.coeff a.n ≠ 0) (b : Bool) :
    p.coeff (index b a.n 0) ≠ 0 := by cases b <;> simp [index,h0,hn]

lemma lower (h0 : p.coeff 0 ≠ 0) (hn : p.coeff a.n ≠ 0) (ha : Spread a p)
    (hi : valid g i) (hj : valid g j) (b : Bool) {y : ℂ}
    (hy : (oriented a g p i j b).eval y = 0) :
    side (a.τ+a.n.size+2) ≤ ‖y‖ := by
  refine Conversion.lower (finalRow a g p i j b) (Nat.lt_size_self a.n) ?_
    (scaled_bound ha b (delta_unit a hi _) (delta_unit a hj _)) hy
  have pos := (perturbed a hi hj (index b a.n 0)).1
  rw [finalRow,row,scaled,mul_div_assoc,div_self (endpoint_nz h0 hn b),
    mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  linarith

theorem position (h0 : p.coeff 0 ≠ 0) (hn : p.coeff a.n ≠ 0) (ha : Spread a p)
    (hi : valid g i) (hj : valid g j) (b : Bool) {y : ℂ}
    (hy : (oriented a g p i j b).eval y = 0) :
    (q a g p i j).IsRoot (point b y) ∧
      side (a.τ+a.n.size+2) ≤ ‖y‖ ∧ side (a.τ+a.n.size+2) ≤ ‖y⁻¹‖ := by
  have lo := lower h0 hn ha hi hj b hy
  have nz := norm_pos_iff.mp ((side_pos _).trans_le lo)
  have link (o : Bool) : Links (q a g p i j) (multiplier p a.n (delta a g true j) o)
      (oriented a g p i j o) o := identity (interval a hj true).1 _ _ _ _
  have unit : 0 < 1+delta a g true j := by linarith [(interval a hj true).1]
  have mul : (multiplier p a.n (delta a g true j) b).eval y ≠ 0 := by
    rw [multiplier,eval_mul,eval_pow,eval_C,eval_X]
    exact mul_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr unit.ne') (endpoint_nz h0 hn b))
      (pow_ne_zero _ nz)
  rw [link b y nz] at hy
  have root : (q a g p i j).IsRoot (point b y) := (mul_eq_zero.mp hy).resolve_left mul
  have other := (link (!b)).root (Oriented.nz b nz) root
  rw [show point (!b) (point b y) = y⁻¹ by cases b <;> simp [point]] at other
  exact ⟨root,lo,lower h0 hn ha hi hj (!b) other⟩

lemma down_dyadic (k : ℕ) (x : ℂ) : Dyadic (down (side k) x) := by
  refine ⟨k,⌊x.re/side k⌋,⌊x.im/side k⌋,?_⟩
  rw [show (2:ℂ)^k = ↑((2:ℝ)^k) by push_cast; rfl]
  have hn : (2:ℝ)^k ≠ 0 := by positivity
  unfold side
  generalize (2:ℝ)^k = t at *
  apply Complex.ext <;> simp [down] <;> field_simp

def mesh (a : Plan.Input) (g : ℕ) := side (a.m g+8)

lemma fine (a : Plan.Input) (g : ℕ) : 256*mesh a g = rad a g := by
  unfold mesh rad side
  rw [pow_add]
  field_simp
  norm_num

abbrev Record (a : Plan.Input) (g : ℕ) (p : ℂ[X]) (i j : ℤ) :=
  Entry (q a g p i j) (rho a g) (mesh a g)

theorem entry_of_witness (h0 : p.coeff 0 ≠ 0) (hn : p.coeff a.n ≠ 0) (ha : Spread a p)
    (hi : valid g i) (hj : valid g j) (b : Bool) {f : Frame} (hs : ‖f.σ‖ ≤ 1)
    {key : Key} (hk : ∃ z, ‖z-center (depth a g) key‖ ≤ rad a g ∧
      (f.localize (oriented a g p i j b)).eval z = 0) :
    ∃ e : Record a g p i j, Dyadic e.x ∧ ∃ z, ‖z-center (depth a g) key‖ ≤ rad a g ∧
      (f.localize (oriented a g p i j b)).eval z = 0 ∧ e.z = point b (f.c+f.σ*z) ∧
      e.x = down (mesh a g) (point b (down (mesh a g) (f.c+f.σ*center (depth a g) key))) := by
  obtain ⟨z,near,root⟩ := hk
  have eq := root
  rw [Frame.localize,eval_comp,eval_add,eval_mul,eval_C,eval_C,eval_X] at eq
  obtain ⟨hq,low,inv⟩ := position h0 hn ha hi hj b eq
  let w := center (depth a g) key
  let x := down (mesh a g) (f.c+f.σ*w)
  have pos : 0 < mesh a g := side_pos _
  have disp : ‖x-(f.c+f.σ*z)‖ ≤ 2*rad a g := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f.c+f.σ*w) _).trans ?_
    rw [add_sub_add_left_eq_sub,← mul_sub,norm_mul,norm_sub_rev w z]
    have small : ‖f.σ‖*‖z-w‖ ≤ rad a g :=
      (mul_le_of_le_one_left (norm_nonneg _) hs).trans near
    unfold x
    linarith [fine a g,floor_error pos (f.c+f.σ*w)]
  have grid := (Boxes.grid (a.τ+a.n.size+2) (a.J g) (a.C g)).1
  obtain ⟨e,hz,hx⟩ := (Conversion.store b hq (ρ:=rho a g) (by unfold rho; positivity)
    (side_le _) (side_pos _) low inv grid.le disp pos (fine a g).le).2
  exact ⟨e,hx.symm ▸ down_dyadic _ _,z,near,root,hz,hx⟩

theorem entry (h0 : p.coeff 0 ≠ 0) (hn : p.coeff a.n ≠ 0) (ha : Spread a p)
    (hi : valid g i) (hj : valid g j) (b : Bool) {f : Frame} (hs : ‖f.σ‖ ≤ 1)
    (M : Model a g f (oriented a g p i j b)) {key : Key} (hk : key ∈ tips M) :
    ∃ e : Record a g p i j, Dyadic e.x ∧ ∃ z, ‖z-center (depth a g) key‖ ≤ rad a g ∧
      (f.localize (oriented a g p i j b)).eval z = 0 ∧ e.z = point b (f.c+f.σ*z) ∧
      e.x = down (mesh a g) (point b (down (mesh a g) (f.c+f.σ*center (depth a g) key))) := by
  exact entry_of_witness h0 hn ha hi hj b hs (terminal_witness M hk)

end CertifiedRoots.AllRoots.Traversal
