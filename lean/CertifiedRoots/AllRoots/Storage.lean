import CertifiedRoots.AllRoots.Budget

/-! Ring-at-a-time, depth-first live storage. The bitmap estimate
pays for the entire eight-level tree even if only a prefix is allocated. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Work
open Finset DyadicRecovery.Plan
variable {a : Input} {g : ℕ}

def width (a : Input) := 2^(a.L-1).size
def bitmap (a : Input) (g : ℕ) := 1+a.blocked g/width a
def fanout (D : ℕ) := 2^((D.size+7)/8)
def tree (D : ℕ) := ∑ i ∈ range 9, fanout D ^ i

theorem width_bounds (a : Input) : a.L ≤ width a ∧ width a ≤ 2*a.L := by
  have h := a.length_bound
  unfold width
  have := Nat.lt_size_self (a.L-1)
  have := size_power (n:=a.L-1) (by omega)
  omega

lemma bitmap_fit (a : Input) (g : ℕ) : a.blocked g < bitmap a g * width a := by
  have : 0 < width a := by have := a.length_bound; have := width_bounds a; omega
  rw [bitmap,add_mul,one_mul]
  have := Nat.mod_lt (a.blocked g) this
  have := Nat.mod_add_div (a.blocked g) (width a)
  rw [mul_comm (width a) _] at this
  omega

theorem bitmap_le (hv : a.Valid g) (hs : a.span = a.L) :
    bitmap a g ≤ 7500000000001*a.n := by
  have hl := a.length_bound
  have ht : a.n ≤ a.n*a.L := Nat.le_mul_of_pos_right _ (by omega)
  have h : a.blocked g ≤ 7500000000000*a.n*a.L := by
    have count := degree_sum hv hs
    have nch := (slots_le a g).trans count
    rw [Input.blocked,max_eq_right hv.selector]
    nlinarith [Nat.mul_le_mul count hv.depth]
  have hu := h.trans (Nat.mul_le_mul_left _ (width_bounds a).1)
  have hp : 0 < width a := by have := width_bounds a; omega
  have := (Nat.le_div_iff_mul_le hp).mp (le_refl (a.blocked g/width a))
  have := Nat.le_of_mul_le_mul_right (this.trans hu) hp
  have := a.positive
  unfold bitmap; omega

lemma geometric {f : ℕ} (h : 2 ≤ f) (k : ℕ) :
    ∑ i ∈ range (k+1), f^i ≤ 2*f^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have h' : 2*f^k ≤ f^(k+1) := by
      rw [pow_succ']; exact Nat.mul_le_mul_right _ h
    omega

theorem tree_bounds {D : ℕ} (hd : 0 < D) :
    D ≤ fanout D ^ 8 ∧ tree D ≤ 512*D := by
  have h := Nat.size_pos.mpr hd
  have hf : 2 ≤ fanout D := by
    simpa [fanout] using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ (D.size+7)/8 by omega)
  have top : fanout D ^ 8 ≤ 256*D := by
    rw [fanout,← pow_mul]
    apply (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show (D.size+7)/8*8 ≤ D.size+7 by omega)).trans
    rw [pow_add]; have := size_power hd; omega
  constructor
  · rw [fanout,← pow_mul]
    exact (Nat.lt_size_self D).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · exact (geometric hf 8).trans (by omega)

/-- Input and output, one live ring, stack and convolution scratch,
the initial list of marks, and the bitmap including internal nodes. -/
def live (a : Input) (g : ℕ) :=
  3*(a.n+1) + a.charts g*(a.degree g+1) +
    (a.m g+8)*(a.degree g+1) + (a.degree g+1)^2 +
    max a.n 1024 + tree (bitmap a g)

theorem live_le (hv : a.Valid g) (hs : a.span = a.L) :
    live a g ≤ 4000000000000000*a.n + 1860*a.L^2 := by
  have ht := (tree_bounds (show 0 < bitmap a g by unfold bitmap; positivity)).2
  have hm := bitmap_le hv hs
  have hcount := degree_sum hv hs
  have hslots := slots_le a g
  have hn := a.positive
  have := a.length_bound
  have hd : a.degree g+1 ≤ 30*a.L := by have := hv.short; omega
  have hdepth : a.m g+8 ≤ 32*a.L := by have := hv.depth; omega
  have hstack : (a.m g+8)*(a.degree g+1)+(a.degree g+1)^2 ≤ 1860*a.L^2 := by
    nlinarith [Nat.mul_le_mul hdepth hd,Nat.pow_le_pow_left hd 2]
  rw [live,Nat.mul_succ (a.charts g)]
  omega

def fixed (b τ : ℕ) : ℝ := b+τ+17

lemma log_factor (a : Input) : (a.L:ℝ) ≤ fixed a.b a.τ * a.n.size := by
  have h : (1:ℝ) ≤ a.n.size := by exact_mod_cast a.size_positive
  unfold Input.L fixed; push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) a.b,Nat.cast_nonneg (α:=ℝ) a.τ]

theorem live_fixed (hv : a.Valid g) (hs : a.span = a.L) :
    (live a g:ℝ) ≤ (4000000000000000 + 3720*(fixed a.b a.τ)^2*series 2)*a.n := by
  have h : (live a g:ℝ) ≤ 4000000000000000*a.n+1860*(a.L:ℝ)^2 :=
    by exact_mod_cast live_le hv hs
  have exp : (2:ℝ)^a.n.size ≤ 2*a.n := by exact_mod_cast size_power a.positive
  have bound := (square_bound a.n.size).trans (mul_le_mul_of_nonneg_left exp (series_pos 2))
  have hL := pow_le_pow_left₀ (by positivity) (log_factor a) 2
  rw [mul_pow] at hL
  linarith [hL.trans (mul_le_mul_of_nonneg_left bound (sq_nonneg _))]

theorem words_fixed (hv : a.Valid g) (hs : a.span = a.L) (s : Sweeps a g) :
    words s ≤ wordConstant * fixed a.b a.τ * (a.n * (a.n.size:ℝ)) ∧
    (29*a.L < a.n → a.n * (a.n.size:ℝ) ≤ 10 * words s) := by
  have hc : 0 ≤ wordConstant := by
    have := chart_nonneg; unfold wordConstant sweepConstant; positivity
  constructor
  · refine (words_le hv hs s).trans ?_
    linarith [mul_le_mul_of_nonneg_left (log_factor a)
      (mul_nonneg hc (Nat.cast_nonneg (α:=ℝ) a.n))]
  · intro hn
    refine le_trans ?_ (words_ge hv hs hn s)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show a.n.size ≤ a.L by
      unfold Input.L; omega)) (by positivity)

end CertifiedRoots.AllRoots.Work
