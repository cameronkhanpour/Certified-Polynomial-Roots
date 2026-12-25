import CertifiedRoots.AllRoots.Bands

/-! Summing full-level charges. A block starts at depth l = 12+x.
Short x doubles, and a fixed-height band pays for disjoint intervals
of length h³. A final jump shortened at the terminal level still pays
the full charge of its starting level. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Work
open Finset DyadicRecovery.Plan

def start (a : Input) := 12 + (a.L.size+3)/4
def stride (a : Input) (g l : ℕ) := min (l-12) ((h a g l)^3)
def beginAt (a : Input) (g : ℕ) : ℕ → ℕ
  | 0 => start a
  | i+1 => beginAt a g i + stride a g (beginAt a g i)
def jumps (a : Input) (g m : ℕ) :=
  ((range m).image (beginAt a g)).filter fun l => l < m
def charge (a : Input) (g l : ℕ) : ℝ := (len a g l:ℝ)*h a g l

variable {a : Input} {g m : ℕ}

lemma start_bound (a : Input) : 12 < start a ∧ a.L.size ≤ 4*(start a-12) := by
  have := Nat.size_pos.mpr (show 0 < a.L by have := a.length_bound; omega)
  unfold start; omega

lemma begin_le (a : Input) (g i : ℕ) : start a + i ≤ beginAt a g i := by
  induction i with
  | zero => simp [beginAt]
  | succ i ih =>
    have pos : 0 < stride a g (beginAt a g i) := lt_min
      (by have := start_bound a; omega) (pow_pos (h_pos ..) _)
    rw [beginAt]; omega

lemma increasing (a : Input) (g : ℕ) : StrictMono (beginAt a g) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [beginAt]
  exact Nat.lt_add_of_pos_right (lt_min (by have := begin_le a g i; have := start_bound a; omega)
    (pow_pos (h_pos ..) _))

theorem in_jumps (l : ℕ) : l ∈ jumps a g m ↔ l < m ∧ ∃ i, beginAt a g i = l := by
  simp only [jumps,mem_filter,mem_image,mem_range]
  constructor
  · rintro ⟨⟨i,_,rfl⟩,lt⟩; exact ⟨lt,i,rfl⟩
  · rintro ⟨lt,i,rfl⟩
    exact ⟨⟨i,by have := begin_le a g i; omega,rfl⟩,lt⟩

lemma gap {i j : ℕ} (hi : i ∈ jumps a g m) (hj : j ∈ jumps a g m) (lt : i < j) :
    i + stride a g i ≤ j := by
  obtain ⟨_,u,rfl⟩ := (in_jumps i).mp hi
  obtain ⟨_,v,rfl⟩ := (in_jumps j).mp hj
  exact (increasing a g).monotone (Nat.succ_le_of_lt ((increasing a g).lt_iff_lt.mp lt))

lemma first {i : ℕ} (hi : i ∈ jumps a g m) : start a ≤ i := by
  obtain ⟨_,u,rfl⟩ := (in_jumps i).mp hi
  exact (Nat.le_add_right ..).trans (begin_le ..)

private lemma doubling (s : Finset ℕ) (p : ∀ i ∈ s, 12 < i)
    (space : ∀ i ∈ s, ∀ j ∈ s, i < j → 2*(i-12) ≤ j-12)
    (u : ℕ) (hu : 0 < u) (low : ∀ i ∈ s, u ≤ i-12) :
    ∑ i ∈ s, 1/((i-12:ℕ):ℝ) ≤ 2/(u:ℝ) := by
  induction s using Finset.strongInductionOn generalizing u with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|ne
    · simp; positivity
    let i := s.min' ne
    have hi : i ∈ s := min'_mem ..
    have h : 0 < (i-12:ℕ) := by have := p i hi; omega
    have hh := ih (s.erase i) (erase_ssubset hi) (fun j hj => p j (mem_erase.mp hj).2)
      (fun j hj k hk => space j (mem_erase.mp hj).2 k (mem_erase.mp hk).2)
      (2*(i-12)) (by omega) (by
        intro j hj
        obtain ⟨ne',mem⟩ := mem_erase.mp hj
        exact space i hi j mem (lt_of_le_of_ne (min'_le s j mem) (Ne.symm ne')))
    rw [← add_sum_erase _ _ hi]
    refine (add_le_add le_rfl hh).trans ?_
    push_cast only [Nat.cast_mul,Nat.cast_ofNat]
    refine le_trans ?_ (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (show (u:ℝ) ≤ (i-12:ℕ) by exact_mod_cast low _ hi))
    field_simp
    norm_num

private lemma doubling_cost (hv : a.Valid g) (hm : m ≤ a.m g+7) (s : Finset ℕ)
    (sub : s ⊆ jumps a g m) (small : ∀ i ∈ s, i-12 ≤ (h a g i)^3) :
    ∑ i ∈ s, charge a g i ≤ 120000*(a.L:ℝ) := by
  let u := start a - 12
  have hu : 0 < u := by unfold u; have := start_bound a; omega
  have low (i) (hi : i ∈ s) : u ≤ i-12 := Nat.sub_le_sub_right (first (sub hi)) 12
  have hsum := doubling s (fun i hi => by have := low i hi; omega)
    (fun i hi j hj lt => by
      have hgap := gap (sub hi) (sub hj) lt
      rw [stride,min_eq_left (small _ hi)] at hgap
      omega) u hu low
  calc
    _ ≤ ∑ i ∈ s, 60000*(a.L:ℝ)*u * (1/((i-12:ℕ):ℝ)) := by
      refine sum_le_sum fun i hi => ?_
      have hx := hu.trans_le (low i hi)
      have b := band hv (((in_jumps i).mp (sub hi)).1.le.trans hm)
      rw [max_eq_right hx] at b
      have hk : len a g i * (i-12) ≤ 2500*a.L :=
        (Nat.mul_le_mul_right _ (show len a g i ≤ 2^h a g i by
          unfold h; have := Nat.lt_size_self (len a g i+2); omega)).trans b
      have hj : h a g i ≤ 24*u := by
        have := h_small hv i
        have := start_bound a
        unfold u at *
        omega
      unfold charge
      rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
      exact_mod_cast (show len a g i*h a g i*(i-12) ≤ 60000*a.L*u by
        nlinarith [Nat.mul_le_mul hk hj])
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
      field_simp
      ring

private theorem packing (s : Finset ℕ) (r : ℕ)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i < j → i+r ≤ j)
    (B : ℕ) (lim : ∀ i ∈ s, i+r ≤ B) : s.card*r ≤ B := by
  have disj : (s:Set ℕ).PairwiseDisjoint (fun i => Ico i (i+r)) := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro k hki hkj
    obtain ⟨u,v⟩ := mem_Ico.mp hki
    obtain ⟨w,x⟩ := mem_Ico.mp hkj
    rcases lt_or_gt_of_ne ne with lt|gt
    · have := sep i hi j hj lt; omega
    · have := sep j hj i hi gt; omega
  have sub : s.biUnion (fun i => Ico i (i+r)) ⊆ range B := by
    intro k hk
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hk
    exact mem_range.mpr ((mem_Ico.mp h).2.trans_le (lim i hi))
  simpa [card_biUnion disj] using card_le_card sub

def zeta2 := ∑' j : ℕ, 1/(j:ℝ)^2

private theorem cubic_cost (hv : a.Valid g) (hm : m ≤ a.m g+7) (s : Finset ℕ)
    (sub : s ⊆ jumps a g m) (big : ∀ i ∈ s, (h a g i)^3 ≤ i-12) :
    ∑ i ∈ s, charge a g i ≤ 35000*(a.L:ℝ)*zeta2 := by
  let B := s.image (h a g)
  have mem : ∀ i ∈ s, h a g i ∈ B := fun i hi => mem_image_of_mem _ hi
  have series := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum B
    (fun _ _ => by positivity)
  rw [← sum_fiberwise_of_maps_to mem]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left series (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨l,_,eq⟩ := mem_image.mp hj
  have hj' : 0 < j := eq ▸ h_pos ..
  let t := s.filter (fun i => h a g i = j)
  have top : t.card * j^3 ≤ (35000*a.L)/2^j := by
    apply packing
    · intro i hi k hk lt
      obtain ⟨hi,eq⟩ := mem_filter.mp hi
      have hgap := gap (sub hi) (sub (mem_filter.mp hk).1) lt
      rwa [stride,min_eq_right (big _ hi),eq] at hgap
    · intro i hi
      obtain ⟨hi,eq⟩ := mem_filter.mp hi
      have b := band hv (((in_jumps i).mp (sub hi)).1.le.trans hm)
      rw [eq] at b
      have hx := big _ hi
      rw [eq] at hx
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      have lt : i+j^3 ≤ 14*max 1 (i-12) := by omega
      nlinarith [Nat.mul_le_mul_right (2^j) lt]
  calc
    _ ≤ ∑ _ ∈ t, (2:ℝ)^j*j := by
      refine sum_le_sum fun i hi => ?_
      have eq' := (mem_filter.mp hi).2
      rw [charge,eq']
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← eq']
      exact_mod_cast (show len a g i ≤ 2^h a g i by
        unfold h; have := Nat.lt_size_self (len a g i+2); omega)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
      have hb := (Nat.le_div_iff_mul_le (by positivity : 0 < 2^j)).mp top
      exact_mod_cast (show t.card*(2^j*j)*j^2 ≤ 35000*a.L by
        rw [show t.card*(2^j*j)*j^2 = t.card*j^3*2^j by ring]
        exact hb)

theorem jump_cost (hv : a.Valid g) (hm : m ≤ a.m g+7) :
    ∑ i ∈ jumps a g m, charge a g i ≤ (120000+35000*zeta2)*a.L := by
  rw [← sum_filter_add_sum_filter_not _ (fun i => i-12 ≤ (h a g i)^3)]
  refine (add_le_add (doubling_cost hv hm _ (filter_subset ..) (fun i hi => (mem_filter.mp hi).2))
    (cubic_cost hv hm _ (filter_subset ..) (fun i hi => (lt_of_not_ge (mem_filter.mp hi).2).le))).trans_eq ?_
  ring

end CertifiedRoots.AllRoots.Work
