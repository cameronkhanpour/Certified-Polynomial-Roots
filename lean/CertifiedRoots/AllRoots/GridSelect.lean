import CertifiedRoots.AllRoots.GridVariation

/-! Selection certificates and marks computed from the scheduled
integer rows. A low-mass node uses its incoming row directly. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Grid
open Polynomial Finset DyadicRecovery DyadicRecovery.Plan DyadicRecovery.Trace Traversal
open scoped Classical
variable {a : Input} {g n E : ℕ} {j : Key} {V : ℂ[X]}

def read (a : Input) (g : ℕ) (V : ℂ[X]) (n : ℕ) (j : Key) :=
  let s := visit a g (a.D g) true V n j
  if s.high a g (a.D g) true ∧ n < a.D g then s.short a g (a.D g) true else s.raw

def selectTree (H : Chart a g V) (E : ℕ) : Tree a g true V :=
  ⟨H,a.D g,le_trans (le_max_right ..) (le_max_right ..),fun n j =>
    2*side E < variation (fullBits a g) (a.degree g) (read a g V n j)⟩

variable (H : Chart a g V)

lemma valid_read (hn : n ≤ a.D g) (hj : j ∈ cells (selectTree H E).branch n) :
    ∃ k u f, (read a g V n j).Valid true (scaled (fullBits a g) (localPoly V n j))
      (a.degree g) (localUnit a g) n k u f := by
  have h := (selectTree H E).valid hn hj
  simp only [read]
  split
  case isTrue hg => exact ⟨_,_,_,h.post (selectTree H E).limit hg.1⟩
  case isFalse => exact ⟨_,_,_,h.row⟩

lemma last_read (hj : j ∈ cells (selectTree H E).branch (a.D g)) (hE : E ≤ a.high g) :
    side (fullBits a g)*(read a g V (a.D g) j).err ≤ side E/64 := by
  have e := terminal_error (selectTree H E) hj
  have eq : read a g V (a.D g) j = (selectTree H E).row (a.D g) j := by
    simp [read,Tree.row,selectTree,Tree.state]
  rw [eq]
  exact e.trans (by linarith [shift_margin hE,side_pos (a.G g)])

def localMarks (a : Input) (g E : ℕ) (r : Row) : Finset ℤ :=
  let k := ⌊-(value (fullBits a g) r).re / side E⌋
  if variation (fullBits a g) (a.degree g) r ≤ 2*side E then Icc (k-2) (k+2) else ∅

lemma local_card (a : Input) (g E : ℕ) (r : Row) : (localMarks a g E r).card ≤ 5 := by
  unfold localMarks
  dsimp only
  split
  · rw [Int.card_Icc]; omega
  · simp

def marks (H : Chart a g V) (E : ℕ) : Finset ℤ :=
  (range (a.D g+1)).biUnion fun n =>
    (cells (selectTree H E).branch n).biUnion fun j => localMarks a g E (read a g V n j)

lemma marks_card (E : ℕ) : (marks H E).card ≤
    5 * ∑ k ∈ range (a.D g+1), (cells (selectTree H E).branch k).card := by
  unfold marks
  rw [mul_sum]
  refine card_biUnion_le.trans (sum_le_sum fun k _ => ?_)
  rw [mul_comm]
  exact card_biUnion_le_card_mul _ _ _ (fun j _ => local_card ..)

set_option maxHeartbeats 900000 in
theorem select (hE : E ≤ a.high g) (i : ℤ) :
    Selector domain V (a.loss g) (side E) i (↑(marks H E)) 0 1 := by
  let t := selectTree H E
  suffices ∀ left n : ℕ, n+left = a.D g → ∀ j ∈ cells t.branch n,
      Selector domain V (a.loss g) (side E) i (↑(marks H E)) (center n j) (side n) by
    simpa [side] using this _ 0 (Nat.zero_add _) (0,0) (by simp [cells])
  intro left
  induction left using Nat.strong_induction_on with
  | ind left ih =>
    intro n h j hj
    have hn : n ≤ a.D g := by omega
    have hn' := hn.trans t.limit
    obtain ⟨k,u,f,valid⟩ := valid_read H hn hj
    let P := localPoly V n j
    let B := fullBits a g
    let d := a.degree g
    let r := read a g V n j
    have hd : P.natDegree ≤ d := shifted_degree H.degree ..
    have hrow := variation_row hd valid
    have bound := variation_error valid hn' hE
    have finish (act : Screen.Decision P (slopeValues B r) (value B r)
        (variation B d r) (side B*r.err) (↑(d+1:ℕ)*side B)
        (side E) (i*side E) (i*side E) (a.loss g) (marks H E)) :
        Selector domain V (a.loss g) (side E) i (marks H E) (center n j) (side n) :=
      Screen.leaf domain rfl (Nat.le_succ_of_le hd) (by unfold d Input.loss; omega)
        (side_pos n) (side_le n) hrow (center_close valid) bound
        (mul_nonneg (Nat.cast_nonneg _) (side_pos _).le) (side_pos E) ⟨le_rfl,le_rfl⟩ act
    by_cases tiny : variation B d r ≤ 2*side E
    · apply finish
      refine .block (value B r).re tiny (by simp; exact div_nonneg (side_pos E).le (by norm_num)) ?_
      intro q hlo hhi
      refine mem_biUnion.mpr ⟨n,mem_range.mpr (by omega),mem_biUnion.mpr ⟨j,hj,?_⟩⟩
      change q ∈ localMarks a g E r
      unfold B d at tiny
      simp only [localMarks,ite_eq_left tiny,mem_Icc]
      exact ⟨hlo,hhi⟩
    by_cases last : n = a.D g
    · apply Selector.endCell
      intro z hz hsq
      have hc : ‖center n j‖ ≤ 1+128*side n := by
        have step := Trace.close hsq (s:=4*side n) le_rfl
        have low := norm_sub_norm_le (center n j) z
        rw [norm_sub_rev] at low
        change ‖z‖ ≤ 1 at hz
        linarith [side_pos n]
      have small : side B*r.err ≤ side E/64 := by
        unfold r
        rw [last]
        exact last_read H (last ▸ hj) hE
      have depth : E+a.C g+d.size+12 ≤ n := last.symm ▸ Screen.planned_depth a g hE le_rfl
      exact (tiny (Screen.small_ending H.degree hc depth (by unfold side; ring)
        H.mass hrow small)).elim
    have active : n < t.stop := lt_of_le_of_ne hn last
    have big : t.high n j := by
      by_contra low
      exact tiny (small_variation hd valid hn' hE (t.tiny active.le hj low))
    by_cases empty : t.clear n j
    · exact finish (.wide (lt_of_not_ge tiny) (t.inner active hj big empty))
    have step : t.branch n j := ⟨t.reached n ▸ hj,active,big,lt_of_not_ge tiny,empty⟩
    apply Selector.branch
    intro x y
    rw [←next_center,←side_next]
    exact ih (left-1) (by omega) _ (by omega) _ (descend hj step x y)

end CertifiedRoots.AllRoots.Grid
