import CertifiedRoots.AllRoots.GridDecisions

/-! The branch predicate includes reachability, so even its global
packing and work statements only charge cells actually visited. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Grid
open Polynomial Finset DyadicRecovery DyadicRecovery.Plan Traversal
open scoped Classical
variable {a : Input} {g n stop k : ℕ} {sel : Bool} {j : Key} {V : ℂ[X]}

lemma length_min (hn : n ≤ extent a g) : 2 ≤ Work.len a g n := by
  have deg := (a.degree_bound g).1
  unfold Work.len
  split
  · omega
  rename_i h
  have cap : extent a g ≤ Work.cap a g := by
    unfold Work.cap fullBits extent Input.G Input.D Input.J
    have := Nat.size_le_size (a.degree_bound g).2
    omega
  have : 1 ≤ Work.cap a g / (n-12) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  omega

lemma probe_positive {r : Row} (h : 1 ≤ r.deg) (sel : Bool) (d k u : ℕ) :
    1 ≤ (r.probe sel d k u).deg := by
  simp only [Row.probe]
  split
  · dsimp only
    rw [Row.sample_q]
    exact le_min h (Nat.mul_pos (by omega) (by omega))
  · exact h

lemma positive_degree (hs : stop ≤ extent a g) (hn : n ≤ stop) (j : Key) :
    1 ≤ (visit a g stop sel V n j).raw.deg := by
  induction n generalizing j with
  | zero =>
    change 1 ≤ Work.len a g 0-1
    have := length_min (Nat.zero_le (extent a g))
    omega
  | succ n ih =>
    simp only [visit,State.advance]
    split
    · let s := visit a g stop sel V n (up j)
      change 1 ≤ Work.len a g (s.base+(n+1-s.base))-1
      by_cases h : s.base ≤ n+1
      · rw [Nat.add_sub_of_le h]
        have := length_min (hn.trans hs)
        omega
      · have prev (m : ℕ) (i : Key) : (visit a g stop sel V m i).base ≤ m := by
          induction m generalizing i with
          | zero => exact le_rfl
          | succ m p =>
            simp only [visit,State.advance]
            split
            · exact le_rfl
            · exact (p _).trans (Nat.le_succ _)
        exact (h ((prev _ _).trans (Nat.le_succ _))).elim
    · exact probe_positive (ih (by omega) (up j)) ..

structure Tree (a : Input) (g : ℕ) (sel : Bool) (V : ℂ[X]) where
  chart : Chart a g V
  stop : ℕ
  limit : stop ≤ extent a g
  extra : Branch

namespace Tree
variable (t : Tree a g sel V)

def state (n : ℕ) (j : Key) := visit a g t.stop sel V n j
def row (n : ℕ) (j : Key) :=
  if n < t.stop then (t.state n j).short a g t.stop sel else (t.state n j).raw
def high (n : ℕ) (j : Key) := (t.state n j).high a g t.stop sel
def clear (n : ℕ) (j : Key) :=
  let r := t.row n j
  Screening.clear (view sel r.poly) r.deg r.err
def action : Branch := fun n j => n < t.stop ∧ t.high n j ∧ t.extra n j ∧ ¬t.clear n j
def branch : Branch := fun n j => j ∈ cells t.action n ∧ t.action n j

lemma reached (n : ℕ) : cells t.branch n = cells t.action n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cells,cells,ih]
    congr 1
    ext j
    simp [branch]

lemma live : Live a g t.stop sel V t.branch := fun _ _ h => h.2.2.1

lemma valid (hn : n ≤ t.stop) (hj : j ∈ cells t.branch n) :
    (t.state n j).Valid a g t.stop sel V n j := visited t.chart t.limit t.live hn hj

lemma row_valid (hn : n < t.stop) (hj : j ∈ cells t.branch n) (big : t.high n j) :
    let s := t.state n j
    (t.row n j).Valid sel (target V (fullBits a g) n (center n j))
      (a.degree g) (localUnit a g) n (s.len a g)
      (s.due a g t.stop-n) ((s.due a g t.stop-n)*(s.len a g+2).size) := by
  rw [row,ite_eq_left hn]
  exact (t.valid hn.le hj).post t.limit big

lemma gap (hn : n < t.stop) (hj : j ∈ cells t.branch n) (big : t.high n j) :
    (t.clear n j → ∀ z, (exactView a g sel V n j).eval z = 0 → 1 < ‖z‖) ∧
    ((∀ z ∈ Metric.ball (0:ℂ) 20, (exactView a g sel V n j).eval z ≠ 0) → t.clear n j) := by
  have hp : 1 ≤ (t.row n j).deg := by
    rw [row,ite_eq_left hn]
    exact probe_positive (positive_degree t.limit hn.le j) ..
  exact (t.row_valid hn hj big).gap (hn.le.trans t.limit) hp
    (((t.valid hn.le hj).cutoff t.limit).2 big)

lemma splits : Splits t.branch (view sel V) := by
  intro n j h
  obtain ⟨hj,hn,big,_,fail⟩ := h
  rw [← t.reached] at hj
  obtain ⟨b,proj⟩ := target_project V sel (fullBits a g) n (center n j)
  change exactView a g sel V n j = _ at proj
  have high := ((t.valid hn.le hj).cutoff t.limit).2 big
  rw [proj] at high
  constructor
  · intro zero
    simp [Work.shift,zero,Shift.circle,Shift.mass,components,threshold] at high
    exact (not_lt_of_ge high) (by positivity)
  · have h' := mt (t.gap hn hj big).2 fail
    push Not at h'
    obtain ⟨z,hz,root⟩ := h'
    rw [proj,Work.shift,eval_mul,eval_C,eval_comp,eval_add,eval_C,eval_mul,eval_C,eval_X] at root
    have hb : b ≠ 0 := by
      intro e
      simp [Work.shift,e,Shift.circle,Shift.mass,components,threshold] at high
      exact (not_lt_of_ge high) (by positivity)
    refine ⟨_,(mul_eq_zero.mp root).resolve_left hb,?_⟩
    rw [add_sub_cancel_left,norm_mul,Work.radius,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (mul_pos (by norm_num) (side_pos _))]
    rw [Metric.mem_ball,dist_zero_right] at hz
    nlinarith [side_pos n]

def pass : Work.Pass (a.degree g) :=
  ⟨view sel V,view_degree sel t.chart.degree,t.branch,t.splits⟩

lemma final_full (hj : j ∈ cells t.branch t.stop) :
    Full a g sel V t.stop (center t.stop j) (t.row t.stop j) := by
  rw [row,ite_eq_right (lt_irrefl _)]
  have last (n : ℕ) (he : n = t.stop) (hj : j ∈ cells t.branch n) :
      (t.state n j).base = n ∧ (t.state n j).offset = 0 ∧
        (t.state n j).anchor = (t.state n j).raw := by
    cases n with
    | zero => exact ⟨rfl,rfl,rfl⟩
    | succ n =>
      rw [cells] at hj
      obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
      obtain ⟨hi,_⟩ := mem_filter.mp hi
      obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp hj
      have valid := t.valid (show n ≤ t.stop by omega) hi
      have low := valid.next (by omega)
      have bound := (gap_bounds a g (valid.before.trans valid.limit)).1
      have tie : n+1 = (t.state n i).due a g t.stop := by
        change (t.state n i).due a g t.stop ≤ t.stop at bound
        omega
      unfold state at *
      rw [visit_next,State.advance]
      simp only [ite_eq_left tie,State.start,and_self]
  obtain ⟨eq,zero,same⟩ := last _ rfl hj
  obtain ⟨c,full,hc⟩ := (t.valid le_rfl hj).full
  rw [zero,mul_zero,add_zero] at hc
  rw [eq,same,←hc] at full
  exact full

end Tree
end CertifiedRoots.AllRoots.Grid
