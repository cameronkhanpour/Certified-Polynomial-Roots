import CertifiedRoots.AllRoots.Work
import CertifiedRoots.AllRoots.Precision
import Mathlib.Analysis.PSeries

/-! Dyadic bands of stored lengths. All constants below are independent
of degree, precision and coefficient height. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Work
open Finset DyadicRecovery.Plan

def cap (a : Input) (g : ℕ) := fullBits a g + a.C g + 2*a.degree g+4
def len (a : Input) (g l : ℕ) :=
  if l ≤ 12 then a.degree g+1 else 1+min (a.degree g) (cap a g / (l-12))
def h (a : Input) (g l : ℕ) := (len a g l+2).size
def weight (a : Input) (g l : ℕ) := (1+(h a g l:ℝ))^6

variable {a : Input} {g l : ℕ}

lemma cap_le (hv : a.Valid g) : cap a g ≤ 1150*a.L := by
  have := precision_le hv
  have := a.length_bound
  have := hv.short
  have := a.length.2
  unfold cap Input.C Input.L at *
  split <;> omega

lemma len_le (a : Input) (g l : ℕ) : len a g l ≤ a.degree g+1 := by
  unfold len; split <;> omega

lemma h_pos (a : Input) (g l : ℕ) : 0 < h a g l := Nat.size_pos.mpr (by omega)

lemma h_small (hv : a.Valid g) (l : ℕ) : h a g l ≤ a.L.size+5 := by
  apply Nat.size_le.mpr
  have := len_le a g l
  have := hv.short
  have := a.length_bound
  have := Nat.lt_size_self a.L
  rw [pow_add]
  omega

lemma h_mono (a : Input) (g : ℕ) : Antitone (h a g) := by
  intro l j le
  apply Nat.size_le_size
  unfold len
  split_ifs
  · rfl
  · omega
  · omega
  · have hh := Nat.div_le_div_left (a:=cap a g)
      (by omega : l-12 ≤ j-12) (by omega)
    omega

lemma weight_mono (a : Input) (g : ℕ) : Antitone (weight a g) := by
  intro l j le
  unfold weight
  gcongr
  exact h_mono a g le

lemma band (hv : a.Valid g) (hl : l ≤ a.m g+7) :
    2^(h a g l)*max 1 (l-12) ≤ 2500*a.L := by
  have hs := h_pos a g l
  have t : 2^(h a g l) ≤ 2*(len a g l+2) := by
    have h1 : 2^(h a g l - 1) ≤ len a g l+2 := Nat.lt_size.mp (by unfold h at *; omega)
    conv_lhs => arg 2; rw [← Nat.sub_add_cancel hs]
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ h1
  have lim : l ≤ 32*a.L := by have := a.length_bound; have := hv.depth; omega
  refine (Nat.mul_le_mul_right _ t).trans ?_
  by_cases early : l ≤ 12
  · rw [max_eq_left (by omega),mul_one]
    have := len_le a g l
    have := hv.short
    have := a.length_bound
    omega
  rw [max_eq_right (by omega : 1 ≤ l-12)]
  have f : min (a.degree g) (cap a g/(l-12)) * (l-12) ≤ 1150*a.L :=
    (Nat.mul_le_mul_right _ (min_le_right _ _)).trans
      ((Nat.div_mul_le_self ..).trans (cap_le hv))
  simp only [len,early,ite_false]
  have hx : l-12 ≤ 32*a.L := by omega
  nlinarith

lemma band_card (hv : a.Valid g) {s : Finset ℕ} (hs : ∀ i ∈ s, i ≤ a.m g+7)
    (j : ℕ) : ((s.filter (fun i => h a g i = j)).card:ℝ)*2^j ≤ 35000*(a.L:ℝ) := by
  let t := s.filter (fun i => h a g i = j)
  change (t.card:ℝ)*2^j ≤ _
  rcases t.eq_empty_or_nonempty with ht|ne
  · simp [ht]
  let i := t.max' ne
  obtain ⟨hi,eq⟩ := mem_filter.mp (show i ∈ t from max'_mem _ _)
  have count : t.card ≤ i+1 := by
    simpa using card_le_card (show t ⊆ range (i+1) from fun _ hm =>
      mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ hm)))
  have ht : t.card ≤ 14*max 1 (i-12) := by omega
  have b := band hv (hs i hi)
  rw [eq] at b
  exact_mod_cast (show t.card*2^j ≤ 35000*a.L by nlinarith [Nat.mul_le_mul_right (2^j) ht])

def series (p : ℕ) : ℝ := ∑' j : ℕ, (j:ℝ)^p * (1/2:ℝ)^j

lemma series_pos (p : ℕ) : 0 ≤ series p := tsum_nonneg (fun _ => by positivity)

lemma sum_series (p : ℕ) (s : Finset ℕ) :
    ∑ j ∈ s, (j:ℝ)^p * (1/2:ℝ)^j ≤ series p :=
  (summable_pow_mul_geometric_of_norm_lt_one p (r:=(1/2:ℝ)) (by norm_num)).sum_le_tsum _
    (fun _ _ => by positivity)

/-- Uniform moment bound, in particular the cubed probe weight. -/
theorem moment (hv : a.Valid g) {s : Finset ℕ} (hs : ∀ i ∈ s, i ≤ a.m g+7)
    (p : ℕ) :
    ∑ i ∈ s, (1+(h a g i:ℝ))^p ≤ 35000*a.L*2^p * series p := by
  let B := s.image (h a g)
  have mem : ∀ i ∈ s, h a g i ∈ B := fun i hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to mem]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_series p B) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨l,_,eq⟩ := mem_image.mp hj
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by rw [← eq]; exact h_pos ..)
  let t := s.filter fun i => h a g i = j
  have count : (t.card:ℝ) ≤ 35000*a.L*(1/2:ℝ)^j := by
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    exact band_card hv hs j
  calc
    _ ≤ ∑ _ ∈ t, (2*(j:ℝ))^p := by
      refine sum_le_sum fun i hi => ?_
      rw [(mem_filter.mp hi).2]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right count (by positivity)).trans_eq ?_
      ring

theorem weights (hv : a.Valid g) (m : ℕ) (hm : m ≤ a.m g+7) :
    ∑ l ∈ range (m+1), weight a g l ^ 3 ≤ 35000*a.L*2^18 * series 18 := by
  simp only [weight,← pow_mul]
  exact moment hv (fun i hi => by have := mem_range.mp hi; omega) 18

end CertifiedRoots.AllRoots.Work
