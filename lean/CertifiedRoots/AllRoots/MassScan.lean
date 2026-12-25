import CertifiedRoots.AllRoots.Output

/-! A coefficient test for arbitrary supports. Credit at a large coefficient
can pay for several smaller errors at other indices. Both directions use
the actual error bounds, including those in gaps of the input. -/

namespace CertifiedRoots.AllRoots.MassScan
open Finset Polynomial DyadicRecovery.Rows

section RealBounds
variable {n : ℕ} {B ε t : ℝ} {x b w : ℕ → ℝ}

/-- Summation by parts with an arbitrary decreasing nonnegative weight. -/
private lemma discount (a v : ℕ → ℝ) (hv : ∀ i, v (i+1) ≤ v i)
    (h : ∀ m ≤ n, 0 ≤ ∑ j ∈ range m, a j) :
    v n * ∑ j ∈ range n, a j ≤ ∑ j ∈ range n, v j * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (fun m hm => h m (by omega))
    refine (mul_le_mul_of_nonneg_right (hv n) (h _ le_rfl)).trans ?_
    rw [sum_range_succ, sum_range_succ, mul_add]
    exact add_le_add ih le_rfl

/-- Compare the increase of the positive part to a single linear price.
On large coordinates a local error already paid in full needs no cap. -/
private lemma price {X D W : ℝ} (hB : 0 < B) (ht : 0 ≤ t)
    (hw : 0 ≤ W) (hd : 0 ≤ D) (hx : X = 0 ∨ B ≤ X) (small : D ≤ B ∨ D ≤ X) :
    max (B*W-t) 0 * (X-D) ≤ B * (max (X*W-t) 0 - max (D*W-t) 0) := by
  rcases le_total (B*W) t with h | h
  · rw [max_eq_right (sub_nonpos.mpr h),zero_mul]
    apply mul_nonneg hB.le
    rw [sub_nonneg]
    rcases small with h' | h'
    · have hD := (mul_le_mul_of_nonneg_right h' hw).trans h
      rw [max_eq_right (sub_nonpos.mpr hD)]
      exact le_max_right ..
    · exact max_le_max (sub_le_sub (mul_le_mul_of_nonneg_right h' hw) le_rfl) le_rfl
  rw [max_eq_left (sub_nonneg.mpr h)]
  have low : (B*W-t)*X ≤ B*max (X*W-t) 0 := by
    rcases hx with rfl | hx
    · simpa using mul_nonneg hB.le (le_max_right ((0:ℝ)*W-t) 0)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left ..) hB.le)
    nlinarith [mul_le_mul_of_nonneg_right hx ht]
  by_cases hD : D ≤ B
  · have high : B*max (D*W-t) 0 ≤ (B*W-t)*D := by
      rw [mul_max_of_nonneg _ _ hB.le,mul_zero]
      exact max_le (by nlinarith [mul_le_mul_of_nonneg_right hD ht])
        (mul_nonneg (sub_nonneg.mpr h) hd)
    rw [mul_sub,mul_sub]
    exact sub_le_sub low high
  · have d := h.trans (mul_le_mul_of_nonneg_right (le_of_not_ge hD) hw)
    rw [max_eq_left (sub_nonneg.mpr d)]
    have hdX := small.resolve_left hD
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sub_le_sub (le_max_left (X*W-t) 0) le_rfl) hB.le)
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hdX)]

private lemma side {N : ℕ} (hB : 0 < B) (ht : 0 ≤ t)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w (i+1) ≤ w i)
    (hb : ∀ i < N, 0 ≤ b i)
    (hx : ∀ i < N, x i = 0 ∨ B ≤ x i)
    (small : ∀ i < N, b i ≤ B ∨ b i ≤ x i)
    (mass : ∀ m ≤ N, ∑ i ∈ range m, b i ≤ ∑ i ∈ range m, x i) :
    ∑ i ∈ range N, max (b i*w i-t) 0 ≤ ∑ i ∈ range N, max (x i*w i-t) 0 := by
  let v := fun i => max (B*w i-t) 0
  have mono (i : ℕ) : v (i+1) ≤ v i :=
    max_le_max (sub_le_sub (mul_le_mul_of_nonneg_left (hw' i) hB.le) le_rfl) le_rfl
  have pre (m : ℕ) (hm : m ≤ N) : 0 ≤ ∑ i ∈ range m, (x i-b i) := by
    rw [sum_sub_distrib]
    exact sub_nonneg.mpr (mass _ hm)
  have h := (mul_nonneg (show 0 ≤ v N from le_max_right ..) (pre N le_rfl)).trans
    (discount (fun i => x i-b i) v mono pre)
  rw [← sub_nonneg, ← sum_sub_distrib]
  apply nonneg_of_mul_nonneg_right _ hB
  rw [mul_sum]
  refine h.trans (sum_le_sum fun i hi => ?_)
  have hi' := mem_range.mp hi
  exact price hB ht (hw i) (hb i hi') (hx i hi') (small i hi')

/-- A prefix and a suffix scan suffice simultaneously for *every* scale
and every threshold. The input may contain any pattern of exact zeros. -/
theorem stable {p q : ℂ[X]} (hB : 0 < B)
    (lo : ∀ i ≤ n, x i ≤ ε * ‖p.coeff i‖)
    (hi : ∀ i ≤ n, ‖(q-p).coeff i‖ ≤ b i)
    (hx : ∀ i ≤ n, x i = 0 ∨ B ≤ x i)
    (small : ∀ i ≤ n, b i ≤ B ∨ b i ≤ x i)
    (pre : ∀ m ≤ n+1, ∑ i ∈ range m, b i ≤ ∑ i ∈ range m, x i)
    (post : ∀ m ≤ n+1, ∑ i ∈ range m, b (n-i) ≤ ∑ i ∈ range m, x (n-i)) :
    Stable n p q ε := by
  intro R hr t ht
  have hb (i : ℕ) (h : i ≤ n) := (norm_nonneg _).trans (hi i h)
  have mid : ∑ i ∈ range (n+1), max (b i*R^i-t) 0 ≤
      ∑ i ∈ range (n+1), max (x i*R^i-t) 0 := by
    rcases le_total R 1 with h | h
    · exact side hB ht (fun i => pow_nonneg hr.le i)
        (fun i => pow_le_pow_of_le_one hr.le h (Nat.le_succ i))
        (fun i hi => hb i (by omega)) (fun i hi => hx i (by omega))
        (fun i hi => small i (by omega)) pre
    · rw [← sum_range_reflect (fun i => max (b i*R^i-t) 0),
          ← sum_range_reflect (fun i => max (x i*R^i-t) 0)]
      simp only [Nat.add_sub_cancel]
      exact side (w := fun i => R^(n-i)) hB ht (fun i => pow_nonneg hr.le _)
        (fun i => pow_le_pow_right₀ h (by omega))
        (fun i _ => hb _ (Nat.sub_le ..)) (fun i _ => hx _ (Nat.sub_le ..))
        (fun i _ => small _ (Nat.sub_le ..)) post
  refine le_trans ?_ (mid.trans ?_)
  · apply sum_le_sum
    intro i h
    exact max_le_max (sub_le_sub (mul_le_mul_of_nonneg_right
      (hi i (Nat.le_of_lt_succ (mem_range.mp h))) (pow_nonneg hr.le _)) le_rfl) le_rfl
  · apply sum_le_sum
    intro i h
    change max (x i * R^i - t) 0 ≤ max (ε * (‖p.coeff i‖ * R^i) - t) 0
    rw [← mul_assoc]
    exact max_le_max (sub_le_sub (mul_le_mul_of_nonneg_right
      (lo i (Nat.le_of_lt_succ (mem_range.mp h))) (pow_nonneg hr.le _)) le_rfl) le_rfl

end RealBounds

/-- One direction, in exact integer units. The state is the current
index, unused credit, and number of processed pairs. -/
def run (x b : ℕ → ℕ) (B : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool × ℕ
  | 0, _, _, work => (true, work)
  | k+1, i, c, work =>
    let u := x i
    let d := b i
    if (u = 0 ∨ B ≤ u) ∧ (d ≤ B ∨ d ≤ u) ∧ d ≤ c + u then
      run x b B k (i+1) (c + u - d) (work+1)
    else (false, work+1)

def check (n B : ℕ) (x b : ℕ → ℕ) : Bool × ℕ :=
  let a := run x b B (n+1) 0 0 0
  if a.1 then run (fun i => x (n-i)) (fun i => b (n-i)) B (n+1) 0 0 a.2
  else a

variable {n B k i c work : ℕ} {x b : ℕ → ℕ}

theorem visits : (run x b B k i c work).2 ≤ work+k := by
  induction k generalizing i c work with
  | zero => simp [run]
  | succ k ih =>
    simp only [run]
    split
    · exact (ih (i:=i+1) (c:=c+x i-b i) (work:=work+1)).trans (by omega)
    · simp

theorem linear (n B : ℕ) (x b : ℕ → ℕ) : (check n B x b).2 ≤ 2*(n+1) := by
  have a := visits (x:=x) (b:=b) (B:=B) (k:=n+1) (i:=0) (c:=0) (work:=0)
  simp only [check]
  split
  · exact visits.trans (by omega)
  · omega

/-- If input credits are bounded by M and i pairs have been processed,
the next sum before subtraction fits in (i+1)*M. -/
theorem accumulator {M : ℕ} (hc : c ≤ i*M) (hx : x i ≤ M) :
    c + x i ≤ (i+1)*M ∧ c + x i - b i ≤ (i+1)*M := by
  rw [Nat.succ_mul]
  omega

private lemma paid (h : (run x b B k i c work).1 = true) :
    (∀ j < k, (x (i+j) = 0 ∨ B ≤ x (i+j)) ∧ (b (i+j) ≤ B ∨ b (i+j) ≤ x (i+j))) ∧
    (∀ m ≤ k, ∑ j ∈ range m, b (i+j) ≤ c + ∑ j ∈ range m, x (i+j)) := by
  induction k generalizing i c work with
  | zero =>
    exact ⟨by simp, fun m hm => by simp [show m = 0 by omega]⟩
  | succ k ih =>
    simp only [run] at h
    split at h
    · rename_i ok
      obtain ⟨loc, budget⟩ := ih h
      constructor
      · rintro (_|j) hj
        · simpa using And.intro ok.1 ok.2.1
        · simpa only [show i+j.succ = i+1+j by omega] using loc j (by omega)
      · rintro (_|m) hm
        · simp
        · rw [sum_range_succ',sum_range_succ']
          have sh (f : ℕ → ℕ) : (∑ j ∈ range m, f (i+(j+1))) =
              ∑ j ∈ range m, f (i+1+j) := by
            exact sum_congr rfl (fun j _ => congrArg f (by omega))
          rw [sh b,sh x]
          simp only [Nat.add_zero]
          specialize budget m (by omega)
          have := ok.2.2
          omega
    · simp at h

/-- Both traces together imply the actual polynomial stability statement.
u converts integer error bounds and budgeted input magnitudes to the same
physical unit. No assumptions on coefficient density or separation enter. -/
theorem sound {u ε : ℝ} {p q : ℂ[X]} (hu : 0 < u) (hB : 0 < B)
    (lo : ∀ i ≤ n, u * x i ≤ ε * ‖p.coeff i‖)
    (hi : ∀ i ≤ n, ‖(q-p).coeff i‖ ≤ u * b i)
    (ok : (check n B x b).1 = true) : Stable n p q ε := by
  simp only [check] at ok
  split at ok
  · rename_i h
    obtain ⟨loc,pre⟩ := paid h
    have post := (paid ok).2
    simp only [Nat.zero_add] at loc pre post
    refine stable (B:=u*B) (by positivity) lo hi ?_ ?_ ?_ ?_
    · intro i hi'
      rcases (loc i (by omega)).1 with e|le
      · left; simp [e]
      · right; gcongr
    · intro i hi'
      rcases (loc i (by omega)).2 with le|le
      · left; gcongr
      · right; gcongr
    · intro m hm
      rw [← mul_sum,← mul_sum]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast pre m hm) hu.le
    · intro m hm
      rw [← mul_sum,← mul_sum]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast post m hm) hu.le
  · contradiction

end CertifiedRoots.AllRoots.MassScan
