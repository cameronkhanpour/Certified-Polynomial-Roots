import CertifiedRoots.AllRoots.Models
import CertifiedRoots.DyadicRecovery.Cover

/-! A finite set of regular rings followed by the boundary ring.
All charts, including those used by the selector before either index
is known, fit into the computed number of slots. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Traversal
open Polynomial Finset DyadicRecovery DyadicRecovery.Plan
open scoped Classical

def radius (i : ℕ) (edge : Bool) : ℝ :=
  1 - (if edge then 1 else 3)/(2*(2:ℝ)^i)

def ringFrames (i : ℕ) (edge : Bool) : Finset Frame :=
  (nthRootsFinset (8*2^i) (1:ℂ)).image (polar (2^i) (i+3) (radius i edge))

def layers : ℕ → Finset Frame
  | 0 => ∅
  | k+1 => layers k ∪ ringFrames (k+1) false

def frames (k : ℕ) := layers k ∪ ringFrames k true

theorem ring_card (i : ℕ) (edge : Bool) : (ringFrames i edge).card ≤ 8*2^i :=
  card_image_le.trans ((Multiset.toFinset_card_le _).trans (card_nthRoots ..))

theorem slots (k : ℕ) : (frames k).card ≤ 8*(3*2^k-2) := by
  have reg : (layers k).card + 16 ≤ 16*2^k := by
    induction k with
    | zero => simp [layers]
    | succ k ih =>
      have bound := (card_union_le (layers k) _).trans
        (Nat.add_le_add_left (ring_card (k+1) false) _)
      rw [layers,pow_succ]
      rw [pow_succ] at bound
      omega
  have bound := (card_union_le (layers k) _).trans
    (Nat.add_le_add_left (ring_card k true) _)
  unfold frames
  omega

lemma regular_mem {k : ℕ} {f : Frame} :
    f ∈ layers k ↔ ∃ j, 1 ≤ j ∧ j ≤ k ∧ f ∈ ringFrames j false := by
  induction k with
  | zero => simp [layers]
  | succ k ih =>
    rw [layers,mem_union,ih]
    constructor
    · rintro (⟨j,hj,hk,h⟩|h)
      · exact ⟨j,hj,by omega,h⟩
      · exact ⟨k+1,by omega,le_rfl,h⟩
    · rintro ⟨j,hj,hk,h⟩
      rcases hk.eq_or_lt with rfl|lt
      · exact Or.inr h
      · exact Or.inl ⟨_,hj,by omega,h⟩

def Covers (a : Input) (f : Frame) (x v : ℂ) :=
  f.c + f.σ*v = x ∧ ‖v‖ ≤ 1 ∧ ‖v‖ + side (a.n.size+6) ≤ f.R

theorem covered (a : Input) {k : ℕ} (hk : 0 < k) (x : ℂ) (hx : ‖x‖ ≤ 1) :
    ∃ f ∈ frames k, ∃ v, Covers a f x v := by
  obtain ⟨i,b,ω,v,hi,le,edge,hω,eq,dist,_⟩ := Cover.ring_cover x hx k hk
  have mem : polar (2^i) (i+3) (radius i b) ω ∈ ringFrames i b :=
    mem_image.mpr ⟨ω,(mem_nthRootsFinset (by positivity) _).mpr hω,rfl⟩
  refine ⟨polar (2^i) (i+3) (radius i b) ω,?_,v,?_,by linarith,?_⟩
  · cases b
    · exact mem_union.mpr (Or.inl (regular_mem.mpr ⟨i,hi,le,mem⟩))
    · specialize edge rfl
      subst i
      exact mem_union.mpr (Or.inr mem)
  · rw [eq]
    simp [polar,radius,div_eq_mul_inv,mul_add,mul_assoc,mul_comm,mul_left_comm]
  · have small : side (a.n.size+6) ≤ 1/60 := by
      apply one_div_le_one_div_of_le (by norm_num)
      exact (by norm_num : (60:ℝ) ≤ 2^6).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    exact (add_le_add le_rfl small).trans dist

variable {a : Input} {g k : ℕ}

theorem rings_fit (hv : a.Valid g) (hd : a.degree g ≠ a.n)
    (hk : 0 < k) (ku : k ≤ a.n.size) (width : a.n ≤ 2^k*a.span) (f : Frame) (hf : f ∈ frames k) :
    Fits a g f := by
  obtain ⟨i,b,hi,le,edge,mem⟩ : ∃ i b, 1 ≤ i ∧ i ≤ k ∧ (b = true → i = k) ∧ f ∈ ringFrames i b := by
    rcases mem_union.mp hf with inr|outer
    · obtain ⟨i,hi,le,mem⟩ := regular_mem.mp inr
      exact ⟨i,false,hi,le,by simp,mem⟩
    · exact ⟨k,true,hk,le_rfl,fun _ => rfl,outer⟩
  obtain ⟨ω,hω,rfl⟩ := mem_image.mp mem
  have h : 2 ≤ (2:ℝ)^i := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi
  have hω' : ω^(2^(i+3):ℕ) = 1 := by
    rw [pow_add,Nat.mul_comm]
    exact (mem_nthRootsFinset (by positivity) _).mp hω
  refine polar_fits hv hd (by exact_mod_cast h) ?_ ?_ (by omega) hω' ?_
  · rw [radius,sub_nonneg,div_le_iff₀ (by positivity)]; split <;> linarith
  · unfold radius; exact sub_le_self _ (by split <;> positivity)
  · push_cast
    cases b
    · left; simp [radius]
    · right
      exact ⟨by simp [radius],by rwa [edge rfl]⟩

structure Atlas (a : Input) (g : ℕ) where
  frame : Fin (a.charts g) → Frame
  fits : ∀ i, Fits a g (frame i)
  cover : ∀ x : ℂ, ‖x‖ ≤ 1 → ∃ i v, Covers a (frame i) x v

def atlas (hv : a.Valid g) : Atlas a g := by
  by_cases hd : a.degree g = a.n
  · have pos : 0 < a.charts g := by
      unfold Input.charts
      have : 0 < 2^max 1 ((a.n-1)/a.span).size := by positivity
      split <;> omega
    refine ⟨fun _ => identityFrame a,fun _ => identity_fits hd,?_⟩
    intro x hx
    refine ⟨⟨0,pos⟩,x,by simp [identityFrame],hx,add_le_add hx ?_⟩
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  let k := max 1 ((a.n-1)/a.span).size
  have hk : 0 < k := by unfold k; omega
  have width : a.n ≤ 2^k*a.span := by
    have h := (Nat.div_lt_iff_lt_mul a.length.1).mp
      (Nat.size_le.mp (show ((a.n-1)/a.span).size ≤ k from le_max_right ..))
    omega
  have card : (frames k).card ≤ a.charts g := by
    simpa [Input.charts,hd,k] using slots k
  let : Nonempty (↥(frames k)) := by
    obtain ⟨f,hf,_⟩ := covered a hk 0 (by simp)
    exact ⟨⟨f,hf⟩⟩
  have ku : k ≤ a.n.size := max_le a.size_positive (Nat.size_le_size
    ((Nat.div_le_self _ _).trans (Nat.sub_le ..)))
  let e := Classical.choice (Function.Embedding.nonempty_of_card_le
    (show Fintype.card (↥(frames k)) ≤ Fintype.card (Fin (a.charts g)) by simpa using card))
  let pick := Function.invFun e
  refine ⟨fun i => (pick i).val,fun i => rings_fit hv hd hk ku width _ (pick i).prop,?_⟩
  intro x hx
  obtain ⟨f,hf,v,ok⟩ := covered a hk x hx
  exact ⟨e ⟨f,hf⟩,v,by rw [show pick (e ⟨f,hf⟩) = ⟨f,hf⟩ from
    Function.leftInverse_invFun e.injective _]; exact ok⟩

end CertifiedRoots.AllRoots.Traversal
