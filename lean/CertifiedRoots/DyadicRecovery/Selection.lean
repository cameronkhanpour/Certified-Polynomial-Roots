import CertifiedRoots.DyadicRecovery.Procedure

/-!
# Deterministic selection from two streams of marked distances

A stream counts every mark, including duplicates. The tiny search and
the paged search can both use just a prefix. In the paged search we
assume the bit contents after writes, then verify the scan, the
first-zero operation and the bit length used to recover its index.
-/

namespace CertifiedRoots.DyadicRecovery.Endpoint

open Polynomial Finset Oriented Trace FastStage2 TropicalStage1 Packing
open Boxes (Entry collect)

def gaps (xs : List ℕ) := range (xs.length + 1) \ xs.toFinset

lemma gaps_nonempty (xs : List ℕ) : (gaps xs).Nonempty := by
  have h : xs.toFinset.card < (range (xs.length+1)).card := by
    rw [card_range]
    exact Nat.lt_succ_of_le (List.toFinset_card_le xs)
  obtain ⟨k, hk, he⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨k, mem_sdiff.mpr ⟨hk,he⟩⟩

def firstGap (xs : List ℕ) := (gaps xs).min' (gaps_nonempty xs)

theorem scan (xs : List ℕ) :
    firstGap xs ≤ xs.length ∧ firstGap xs ∉ xs ∧ ∀ i < firstGap xs, i ∈ xs := by
  have h : firstGap xs ∈ gaps xs := min'_mem _ _
  simp only [gaps, mem_sdiff, mem_range, Nat.lt_succ_iff, List.mem_toFinset] at h
  refine ⟨h.1,h.2,?_⟩
  intro i hi
  by_contra he
  have hm : i ∈ gaps xs := mem_sdiff.mpr ⟨mem_range.mpr (by omega),
    by simpa only [List.mem_toFinset] using he⟩
  exact (not_le_of_gt hi) (min'_le _ _ hm)

/-- New set bits after adding one, equivalent to Python's
infinite complement of w AND (w+1). -/
def lowest (w : ℕ) := Nat.bitwise (fun x y => !x && y) w (w+1)

lemma low_bits (i w : ℕ) (free : w.testBit i = false)
    (before : ∀ j < i, w.testBit j = true) (k : ℕ) :
    (!(w.testBit k) && (w+1).testBit k) = decide (i = k) := by
  induction i generalizing w k with
  | zero =>
    have even : w%2 ≠ 1 := by simpa using free
    cases k with
    | zero =>
      have ho : (w+1)%2 = 1 := by omega
      simp [free,ho]
    | succ k =>
      have eq : (w+1)/2 = w/2 := by omega
      simp only [Nat.testBit_succ,eq]
      cases (w/2).testBit k <;> simp
  | succ i ih =>
    have h := before 0 (by omega)
    have odd : w%2 = 1 := by simpa using h
    cases k with
    | zero => simp only [h, Bool.not_true, Bool.false_and]; simp
    | succ k =>
      have eq : (w+1)/2 = w/2+1 := by omega
      have head : ∀ j < i, (w/2).testBit j = true := by
        intro j hj
        simpa only [Nat.testBit_succ] using before (j+1) (by omega)
      rw [Nat.testBit_succ] at free
      simp only [Nat.testBit_succ,eq,Nat.succ.injEq]
      exact ih (w/2) free head k

theorem lowest_size (i w : ℕ) (free : w.testBit i = false)
    (before : ∀ j < i, w.testBit j = true) : (lowest w).size = i+1 := by
  have eq : lowest w = 2^i := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [lowest, Nat.testBit_bitwise (by decide),Nat.testBit_two_pow]
    exact low_bits i w free before k
  exact eq ▸ Nat.size_pow

/-- The paged scan stops inside the inspected prefix, skips exactly the
full words before it, and recovers the same distance as a byte scan. -/
theorem paged (xs : List ℕ) (W capacity : ℕ) (words : ℕ → ℕ)
    (hW : 0 < W) (cap : xs.length ≤ capacity)
    (stored : ∀ j k, (words j).testBit k =
      decide (k < W ∧ W*j+k ≤ capacity ∧ W*j+k ∈ xs)) :
    ∃ a ≤ xs.length/W, (∀ j < a, words j = 2^W-1) ∧ words a ≠ 2^W-1 ∧
      W*a + ((lowest (words a)).size-1) = firstGap xs := by
  obtain ⟨short,free,prior⟩ := scan xs
  let a := firstGap xs / W
  let i := firstGap xs % W
  have hi : i < W := Nat.mod_lt _ hW
  have eq : W*a+i = firstGap xs := Nat.div_add_mod _ _
  have bit (j k : ℕ) (hk : k < W) (hx : W*j+k < firstGap xs) :
      (words j).testBit k = true := by
    rw [stored,decide_eq_true_iff]
    exact ⟨hk,by omega,prior _ hx⟩
  have hz : (words a).testBit i = false := by simp [stored,eq,free]
  refine ⟨a,Nat.div_le_div_right short,?_,?_,?_⟩
  · intro j hj
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hk : k < W
    · have h := Nat.mul_le_mul_left W (show j+1 ≤ a from hj)
      rw [Nat.mul_succ] at h
      rw [bit j k hk (by omega), decide_eq_true hk]
    · simp [stored,hk]
  · intro h
    simp [h,hi] at hz
  · rw [lowest_size i _ hz (fun j hj => bit a j (by omega) (by omega))]
    omega

/-- Raw distances are allowed to occur more than once, even across charts. -/
structure Journal (a : Plan.Input) (g : ℕ) where
  records : List ℕ
  depth : ℕ
  limit : depth ≤ a.m g + 7
  visits : Fin (a.charts g) → ℕ → ℕ
  initial : ∀ c, visits c 0 ≤ 1
  split : ∀ c i, i < depth → ∃ s, Level (a.degree g) s ∧ visits c (i+1) ≤ 4*s.card
  count : records.length ≤ 5 * ∑ c, ∑ i ∈ range (depth+1), visits c i

variable {a : Plan.Input} {g : ℕ}

def Journal.index (s : Journal a g) : ℤ := 2^g - (firstGap s.records : ℤ)
def Journal.used (s : Journal a g) : Finset ℤ :=
  s.records.toFinset.image fun k : ℕ => (2:ℤ)^g - (k:ℤ)

theorem Journal.fits (s : Journal a g) (hv : a.Valid g) :
    s.records.length ≤ a.blocked g := by
  have h := sum_le_sum (s:=univ) (fun c _ =>
    full_visits (a.degree_bound g).1 hv.start s.limit (s.visits c) (s.initial c) (s.split c))
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  unfold Plan.Input.blocked
  rw [max_eq_right hv.selector,mul_assoc]
  exact s.count.trans (Nat.mul_le_mul_left 5 h)

/-- No bound on the largest stored distance is needed. -/
theorem Journal.chosen (s : Journal a g) (hg : 0 < g) (hv : a.Valid g)
    (cap : a.blocked g < 2^(g-1)) :
    valid g s.index ∧ s.index ∉ s.used ∧
      ∀ j, s.index < j → j ≤ 2^g → j ∈ s.used := by
  obtain ⟨h₁,h₂,h₃⟩ := scan s.records
  have upper : (firstGap s.records : ℤ) < (2:ℤ)^(g-1) := by
    exact_mod_cast (h₁.trans (s.fits hv)).trans_lt cap
  have double : (2:ℤ)^g = 2^(g-1)*2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hg, pow_succ]
  unfold Journal.index Journal.used valid
  refine ⟨⟨by omega,by omega⟩,?_,?_⟩
  · intro h
    obtain ⟨k,hk,he⟩ := mem_image.mp h
    have eq : k = firstGap s.records := by omega
    exact h₂ (eq ▸ List.mem_toFinset.mp hk)
  · intro j hj htop
    let k := ((2:ℤ)^g-j).toNat
    have ht : (k : ℤ) = (2:ℤ)^g-j := Int.toNat_of_nonneg (by omega)
    exact mem_image.mpr ⟨k,List.mem_toFinset.mpr (h₃ k (by omega)),by omega⟩

noncomputable section

def measuredSpread (n : ℕ) (h : ℕ → ℕ) :=
  ((range (n+1)).sup h).size - (min (h 0) (h n)).size + 3

/-- The computed bit-length difference bounds both orientations. For a
binary64 input take e = 1074 and f = 1024. The integer conversion is
represented by the equality for h under one common scale A. -/
theorem measured {p : ℂ[X]} (h0 : p.coeff 0 ≠ 0) (h1 : p.coeff a.n ≠ 0)
    (h : ℕ → ℕ) (hτ : a.τ = measuredSpread a.n h)
    (A : ℝ) (hA : 0 < A) (eq : ∀ j ≤ a.n, A * peak (p.coeff j) = h j)
    (e f : ℕ) (scale : A ≤ 2^e) (upper : ∀ j ≤ a.n, peak (p.coeff j) < 2^f) :
    a.τ ≤ e+f+2 ∧ Spread a p := by
  let U := (range (a.n+1)).sup h
  let V := min (h 0) (h a.n)
  have high (j : ℕ) (hj : j ≤ a.n) : h j ≤ U :=
    Finset.le_sup (f:=h) (mem_range.mpr (by omega))
  have positive (j : ℕ) (hj : j ≤ a.n) (hn : p.coeff j ≠ 0) : 0 < h j := by
    have hp : 0 < peak (p.coeff j) := by
      by_contra! he
      unfold peak at he
      obtain ⟨hr,hi⟩ := max_le_iff.mp he
      apply hn
      exact Complex.ext (abs_nonpos_iff.mp hr) (abs_nonpos_iff.mp hi)
    have hh := mul_pos hA hp
    rw [eq j hj] at hh
    exact_mod_cast hh
  have pv : 1 ≤ V.size := Nat.size_pos.mpr
    (lt_min (positive 0 (by omega) h0) (positive a.n le_rfl h1))
  have hv : V ≤ U := (min_le_left _ _).trans (high 0 (by omega))
  have pu : U.size ≤ e+f := by
    apply Nat.size_le.mpr
    obtain ⟨j,hj,hu⟩ := Finset.exists_mem_eq_sup (range (a.n+1)) (by simp) h
    have hj' : j ≤ a.n := Nat.le_of_lt_succ (mem_range.mp hj)
    have hU : (U:ℝ) < (2:ℝ)^(e+f) := calc
      (U:ℝ) = (h j:ℝ) := by unfold U; rw [hu]
      _ = A * peak (p.coeff j) := (eq j hj').symm
      _ < A * 2^f := mul_lt_mul_of_pos_left (upper j hj') hA
      _ ≤ 2^e * 2^f := mul_le_mul_of_nonneg_right scale (by positivity)
      _ = _ := (pow_add _ _ _).symm
    exact_mod_cast hU
  change a.τ = U.size - V.size + 3 at hτ
  have le := Nat.size_le_size hv
  refine ⟨by omega,from_exponents a pv le hτ A hA ?_ ?_⟩
  · intro j hj
    rw [eq j hj]
    exact_mod_cast (high j hj).trans (Nat.lt_size_self U).le
  · intro b
    have hl : V ≤ h (index b a.n 0) := by cases b <;> simp [index,V]
    rw [eq _ (by cases b <;> simp [index])]
    exact_mod_cast (Nat.lt_size.mp (show V.size-1 < V.size by omega)).trans hl

/-- The grid loop fixes a sufficient capacity for the actual first-gap
choices. A second search receives the first index as input. Given the
packing, chart and emission traces, no position or escape hypothesis
is needed for either orientation. -/
theorem deterministic {δ : ℝ} (hδ : 0 < δ) {p : ℂ[X]}
    {f : ℕ → ℝ} (hf : IsDiscreteConcave a.n f)
    (hcoeff : ∀ k ≤ a.n, ‖p.coeff k‖ ≤ Real.exp (f k))
    (h0 : p.coeff 0 ≠ 0) (h1 : p.coeff a.n ≠ 0) (ha : Spread a p) :
    ∃ g, a.Run (a.n.size+1) g ∧ a.Valid g ∧
    ∀ (front : Journal a g) (back : ℤ → Journal a g),
      let i := front.index
      let j := (back i).index
      let used := fun o : Bool => if o then (back i).used else front.used
      valid g i ∧ valid g j ∧
      ∀ xs : List (Entry (q a g p i j) (rho a g) δ),
        (∀ b z, (q a g p i j).IsRoot z → ‖point b z‖ ≤ 1 →
          Nonempty (Local a g p i j used (fun w => ∃ e ∈ xs, e.z=w)
            ((collect xs).length = a.n) b (point b z))) →
        ∃ h : (collect xs).length = a.n,
          Near a.n f p (prodPoly (p.coeff a.n) (Boxes.row (collect xs) h Entry.x))
            (1/(2:ℝ)^a.b) := by
  obtain ⟨g,run,hg,_,hv,cap⟩ := a.plan
  have capacity : a.blocked g < 2^(g-1) := by
    rw [Plan.Input.blocked, max_eq_right hv.selector]
    exact cap
  refine ⟨g,run,hv,?_⟩
  intro front back i j used
  obtain ⟨hi,hoi,_⟩ := front.chosen hg hv capacity
  obtain ⟨hj,hoj,_⟩ := (back i).chosen hg hv capacity
  refine ⟨hi,hj,?_⟩
  intro xs charts
  exact complete (used:=used) hδ hf hcoeff h0 h1 ha hi hj hoi hoj xs charts

end
end CertifiedRoots.DyadicRecovery.Endpoint
