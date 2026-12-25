import CertifiedRoots.DyadicRecovery.Slope
import Mathlib.Data.Int.Interval

/-!
# Counting visits and blocked grid positions

A local test can postpone a bounded number of decisions freely.
Every other split below the initial levels must have a witness zero
within 1280 center spacings. Here R is twice the spacing, so it is
the base test radius or the multiscale test radius divided by 32.
Both 524 base radii and 20 multiscale radii fit this window.
-/

namespace CertifiedRoots.DyadicRecovery.Packing

open Finset Complex
noncomputable section

def window (x : ℝ) : Finset ℤ := Icc (⌊x⌋-1280) (⌊x⌋+1280)

lemma slot {x : ℝ} {a : ℤ} (h : |x-a| ≤ 1280) : a ∈ window x := by
  rw [window,mem_Icc]
  obtain ⟨l,r⟩ := abs_le.mp h
  have hu : (⌊x⌋:ℝ) ≤ (a:ℝ)+1280 := by linarith [Int.floor_le x]
  have hl : (a:ℝ) < (⌊x⌋:ℝ)+1281 := by linarith [Int.lt_floor_add_one x]
  have hu' : ⌊x⌋ ≤ a+1280 := by exact_mod_cast hu
  have hl' : a < ⌊x⌋+1281 := by exact_mod_cast hl
  omega

lemma slots (x : ℝ) : (window x).card = 2561 := by
  rw [window,Int.card_Icc]
  omega

def lattice (c : ℂ) (R : ℝ) (j : ℤ × ℤ) : ℂ :=
  c + ⟨j.1*R/2,j.2*R/2⟩

def around (c : ℂ) (R : ℝ) (z : ℂ) :=
  window (2*(z.re-c.re)/R) ×ˢ window (2*(z.im-c.im)/R)

lemma count_box (c : ℂ) (R : ℝ) (z : ℂ) : (around c R z).card = 2561^2 := by
  rw [around,card_product,slots,slots,sq]

lemma close_slot {x c R : ℝ} (hr : 0 < R) {j : ℤ}
    (h : |x-(c+j*R/2)| ≤ 640*R) : j ∈ window (2*(x-c)/R) := by
  apply slot
  rw [div_sub' hr.ne', abs_div, abs_of_pos hr, div_le_iff₀ hr]
  rw [abs_le] at h ⊢
  constructor <;> linarith

lemma close {z c : ℂ} {R : ℝ} (hr : 0 < R) {j : ℤ × ℤ}
    (h : ‖z-lattice c R j‖ ≤ 640*R) : j ∈ around c R z := by
  rw [around,mem_product]
  exact ⟨close_slot hr ((abs_re_le_norm _).trans h),
         close_slot hr ((abs_im_le_norm _).trans h)⟩

theorem children (s delayed : Finset (ℤ × ℤ)) (v : Finset ℂ)
    {d : ℕ} (hv : v.card ≤ d) (hd : delayed.card ≤ 128*d)
    (c : ℂ) {R : ℝ} (hr : 0 < R)
    (h : ∀ j ∈ s, j ∈ delayed ∨ ∃ z ∈ v, ‖z-lattice c R j‖ ≤ 640*R) :
    4*s.card ≤ 4*(2561^2+128)*d := by
  classical
  let active := v.biUnion (around c R)
  have ha : active.card ≤ 2561^2*d := by
    apply (card_biUnion_le_card_mul v _ (2561^2) (fun z _ => (count_box c R z).le)).trans
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ hv
  have hs : s ⊆ active ∪ delayed := by
    intro j hj
    rcases h _ hj with hx|⟨z,hz,he⟩
    · exact mem_union.mpr (Or.inr hx)
    · exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨z,hz,close hr he⟩))
  have hn := (card_le_card hs).trans (card_union_le active delayed)
  exact (Nat.mul_le_mul_left 4 hn).trans (by omega)

/-- Early levels can visit their whole grid before the ancestor test. -/
def Level (d : ℕ) (s : Finset (ℤ × ℤ)) :=
  s.card ≤ 256 ∨ ∃ (v : Finset ℂ) (delayed : Finset (ℤ × ℤ)) (c : ℂ) (R : ℝ),
    v.card ≤ d ∧ delayed.card ≤ 128*d ∧ 0 < R ∧
    ∀ j ∈ s, j ∈ delayed ∨ ∃ z ∈ v, ‖z-lattice c R j‖ ≤ 640*R

lemma per_level {d : ℕ} (hd : 1 ≤ d) {s : Finset (ℤ × ℤ)} (hs : Level d s) :
    4*s.card ≤ 4*(2561^2+128)*d := by
  rcases hs with h|⟨v,delayed,c,R,hv,hb,hr,h⟩
  · omega
  · exact children _ delayed v hv hb c hr h

theorem visits {d D : ℕ} (hd : 1 ≤ d) (V : ℕ → ℕ)
    (h0 : V 0 ≤ 1)
    (h : ∀ i < D, ∃ s, Level d s ∧ V (i+1) ≤ 4*s.card) :
    ∑ i ∈ range (D+1), V i ≤ 1+4*(2561^2+128)*d*D := by
  induction D with
  | zero => simpa using h0
  | succ D ih =>
    obtain ⟨s,hs,hv⟩ := h D (by omega)
    have hstep := hv.trans (per_level hd hs)
    have hprev := ih (fun i hi => h i (by omega))
    rw [sum_range_succ, Nat.mul_succ]
    omega

/-- Count m+7 levels, which also suffices for the shorter selector and
the m+2-level reference count. -/
theorem full_visits {d m D : ℕ} (hd : 1 ≤ d) (hm : 17 ≤ m) (hD : D ≤ m+7)
    (V : ℕ → ℕ) (h0 : V 0 ≤ 1)
    (h : ∀ i < D, ∃ s, Level d s ∧ V (i+1) ≤ 4*s.card) :
    ∑ i ∈ range (D+1), V i ≤ 1+2^25*d*(m+2) := by
  apply (visits hd V h0 h).trans
  have h1 : 4*(2561^2+128)*D ≤ 2^25*(m+2) := by omega
  have h2 := Nat.mul_le_mul_right d h1
  nlinarith

/-- Even if every visited square records five distinct integers and
different charts never share one, some index is left in the upper half. -/
theorem available {d m D c g : ℕ} (hd : 1 ≤ d) (hg : 0 < g)
    (hm' : 17 ≤ m) (hD : D ≤ m+7)
    (cap : 5*c*(1+2^25*d*(m+2)) < 2^(g-1))
    (V : Fin c → ℕ → ℕ) (marked : Fin c → Finset ℤ)
    (h0 : ∀ a, V a 0 ≤ 1)
    (hv : ∀ a i, i < D → ∃ s, Level d s ∧ V a (i+1) ≤ 4*s.card)
    (hm : ∀ a, (marked a).card ≤ 5*∑ i ∈ range (D+1), V a i) :
    ∃ j : ℤ, 2^(g-1) < j ∧ j ≤ 2^g ∧ j ∉ Finset.univ.biUnion marked := by
  have h := card_biUnion_le_card_mul univ marked (5*(1+2^25*d*(m+2))) (fun a _ =>
    (hm a).trans (Nat.mul_le_mul_left 5 (full_visits hd hm' hD (V a) (h0 a) (hv a))))
  rw [card_univ,Fintype.card_fin,← mul_assoc,mul_comm c 5] at h
  have hc : (Ioc ((2:ℤ)^(g-1)) (2^g)).card = 2^(g-1) := by
    have e : (2:ℤ)^g - 2^(g-1) = 2^(g-1) := by
      conv_lhs => lhs; rw [← Nat.sub_add_cancel hg, pow_succ]
      ring
    rw [Int.card_Ioc,e]
    have p : (2:ℤ)^(g-1) = ((2^(g-1):ℕ):ℤ) := by norm_cast
    rw [p, Int.toNat_natCast]
  obtain ⟨j,hj,hout⟩ := exists_mem_notMem_of_card_lt_card (h.trans_lt (cap.trans_eq hc.symm))
  exact ⟨j,(mem_Ioc.mp hj).1,(mem_Ioc.mp hj).2,hout⟩

end
end CertifiedRoots.DyadicRecovery.Packing
