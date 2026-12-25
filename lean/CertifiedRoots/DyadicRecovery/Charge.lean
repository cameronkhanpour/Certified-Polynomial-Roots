import CertifiedRoots.DyadicRecovery.Words

/-!
# Summing pair interactions in the multiscale search

The expensive part of the short-vector estimate is a weighted sum
of apparent local degrees. A full bound on each level separately loses
a logarithm. Here the distant terms are summed by a potential that
telescopes across levels. Roots are indexed to include repetitions.
-/

namespace CertifiedRoots.DyadicRecovery.Charge

open Finset
noncomputable section

/-- The weight of a zero in a local model. -/
def weight (R d : ℝ) : ℝ := if d = 0 then 1 else min 1 (R/d)

/-- Potential of an ordered pair at distance s and weighted scale t. -/
def potential (s t : ℝ) : ℝ := min 1 (t/s)

def link (s t : ℝ) : ℝ := if 0 < s ∧ t ≤ s then 2*t/s else 0

lemma link_nonneg {s t : ℝ} (ht : 0 ≤ t) : 0 ≤ link s t := by
  unfold link
  split
  next hs => have := hs.1; positivity
  next => exact le_rfl

lemma decay {s t u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (h : 2*u ≤ t) :
    link s t ≤ 4*(potential s t-potential s u) := by
  unfold link potential
  split
  next hx =>
    have hp := hx.1
    rw [min_eq_right ((div_le_one hp).mpr hx.2),
        min_eq_right ((div_le_one hp).mpr (by linarith [hx.2]))]
    field_simp
    linarith
  next =>
    have hm := min_le_min_left (1:ℝ) (div_le_div_of_nonneg_right
      (show u ≤ t by linarith) hs)
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr hm)

/-- A uniform cost per *pair*, even for coincident roots and any
number of levels. -/
lemma per_pair {s : ℝ} (hs : 0 ≤ s) (t : ℕ → ℝ)
    (ht : ∀ i, 0 ≤ t i) (h : ∀ i, 2*t (i+1) ≤ t i) (m : ℕ) :
    ∑ i ∈ range m, link s (t i) ≤ 4 := by
  calc
    _ ≤ ∑ i ∈ range m, 4*(potential s (t i)-potential s (t (i+1))) :=
      sum_le_sum fun i _ => decay hs (ht _) (h i)
    _ = 4*(potential s (t 0)-potential s (t m)) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub' (fun i => potential s (t i))]
    _ ≤ 4 := by
      have h0 : potential s (t 0) ≤ 1 := min_le_left _ _
      have hm : 0 ≤ potential s (t m) :=
        le_min (by norm_num) (div_nonneg (ht _) hs)
      linarith

lemma far {R W : ℝ} (hr : 0 < R) (hw : 1 ≤ W)
    {a b c : ℂ} (hb : dist c b ≤ 41*R)
    (h : 256*(W*R) < dist c a) :
    W * weight R (dist c a) ≤ link (dist a b) (W*R) := by
  have hw₀ : 0 ≤ W := by linarith
  have hm := le_mul_of_one_le_left hr.le hw
  have hd : 0 < dist c a := by linarith
  have h₁ : dist c a ≤ dist c b + dist a b := by
    rw [dist_comm a b]; exact dist_triangle _ _ _
  have h₂ : dist a b ≤ dist c a + dist c b := by
    rw [dist_comm c a]; exact dist_triangle _ _ _
  have hp : 0 < dist a b := by linarith
  unfold weight link
  rw [ite_eq_right hd.ne', ite_eq_left (show 0 < dist a b ∧ W*R ≤ dist a b from
    ⟨hp,by linarith⟩)]
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hw₀).trans ?_
  rw [← mul_div_assoc,div_le_div_iff₀ hd hp,mul_assoc]
  have hne : dist a b ≤ 2*dist c a := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hne (mul_nonneg hw₀ hr.le)]

variable {ι : Type*}

lemma point (z : Finset ι) (root : ι → ℂ) {c a : ℂ} {R W : ℝ}
    (hr : 0 < R) (hw : 1 ≤ W) (near : ∃ j ∈ z, dist c (root j) ≤ 41*R) :
    W * weight R (dist c a) ≤
      (if dist c a ≤ 256*(W*R) then W else 0) +
      ∑ j ∈ z, if dist c (root j) ≤ 41*R then link (dist a (root j)) (W*R) else 0 := by
  have hw₀ : 0 ≤ W := by linarith
  have ht := mul_nonneg hw₀ hr.le
  have h₀ (j : ι) : 0 ≤ if dist c (root j) ≤ 41*R then link (dist a (root j)) (W*R)
      else 0 := by split <;> [exact link_nonneg ht; exact le_rfl]
  split
  next =>
    have hl : weight R (dist c a) ≤ 1 := by
      unfold weight
      split <;> [exact le_rfl; exact min_le_left _ _]
    exact le_add_of_le_of_nonneg (mul_le_of_le_one_right hw₀ hl) (sum_nonneg fun i _ => h₀ i)
  next h =>
    obtain ⟨j,hj,hc⟩ := near
    rw [zero_add]
    have hn := single_le_sum (f := fun i =>
      if dist c (root i) ≤ 41*R then link (dist a (root i)) (W*R) else 0)
      (fun i _ => h₀ i) hj
    rw [ite_eq_left hc] at hn
    exact (far hr hw hc (lt_of_not_ge h)).trans hn

/-- The two counting hypotheses use the grid spacing R/64.
One is at a growing distance, the other has fixed radius 41R. -/
lemma level (z : Finset ι) (root : ι → ℂ) (cells : Finset ℂ) (a : ℂ)
    {R W A B : ℝ} (hr : 0 < R) (hw : 1 ≤ W)
    (near : ∀ c ∈ cells, ∃ j ∈ z, dist c (root j) ≤ 41*R)
    (hA : ((cells.filter fun c => dist c a ≤ 256*(W*R)).card:ℝ) ≤ A*W^2)
    (hB : ∀ j ∈ z, ((cells.filter fun c => dist c (root j) ≤ 41*R).card:ℝ) ≤ B) :
    ∑ c ∈ cells, W*weight R (dist c a) ≤
      A*W^3 + ∑ j ∈ z, B * link (dist a (root j)) (W*R) := by
  have hw₀ : 0 ≤ W := by linarith
  apply (sum_le_sum (s:=cells) (fun c hc => point z root (a:=a) hr hw (near c hc))).trans
  rw [sum_add_distrib]
  apply add_le_add
  · rw [← sum_filter, sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hA hw₀).trans_eq (by ring)
  · rw [sum_comm]
    refine sum_le_sum fun j hj => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hB j hj) (link_nonneg (mul_nonneg hw₀ hr.le))

/-- The O(dL+d²) part of the short-vector bound. The expression
uses the actual sum of cubed weights, of order L. The top cell,
which has no split parent, can be paid for separately. -/
theorem all (z : Finset ι) (root : ι → ℂ) (cells : ℕ → Finset ℂ) (m : ℕ)
    (R W : ℕ → ℝ) {A B : ℝ} (hb : 0 ≤ B)
    (hr : ∀ i, 0 < R i) (hw : ∀ i, 1 ≤ W i)
    (hr' : ∀ i, 2*R (i+1) = R i) (hw' : ∀ i, W (i+1) ≤ W i)
    (near : ∀ i < m, ∀ c ∈ cells i, ∃ j ∈ z, dist c (root j) ≤ 41*R i)
    (hA : ∀ i < m, ∀ k ∈ z,
      (((cells i).filter fun c => dist c (root k) ≤ 256*(W i*R i)).card:ℝ) ≤ A*(W i)^2)
    (hB : ∀ i < m, ∀ j ∈ z,
      (((cells i).filter fun c => dist c (root j) ≤ 41*R i).card:ℝ) ≤ B) :
    (∑ i ∈ range m, ∑ c ∈ cells i, ∑ k ∈ z, W i*weight (R i) (dist c (root k))) ≤
      z.card * (A * (∑ i ∈ range m, W i^3) + z.card * (4*B)) := by
  have ht (i : ℕ) : 0 ≤ W i*R i :=
    mul_nonneg (le_trans zero_le_one (hw i)) (hr i).le
  have step (i : ℕ) : 2*(W (i+1)*R (i+1)) ≤ W i*R i := by
    rw [mul_left_comm,hr']
    exact mul_le_mul_of_nonneg_right (hw' i) (hr i).le
  simp_rw [Finset.sum_comm (s:=cells _) (t:=z)]
  rw [sum_comm]
  conv_rhs => rw [← nsmul_eq_mul,← Finset.sum_const]
  refine sum_le_sum fun k hk => ?_
  apply (sum_le_sum (s:=range m) (fun i hi => level z root (cells i) (root k)
    (hr i) (hw i) (near i (mem_range.mp hi)) (hA i (mem_range.mp hi) k hk)
    (hB i (mem_range.mp hi)))).trans
  rw [sum_add_distrib,← Finset.mul_sum]
  apply add_le_add le_rfl
  rw [sum_comm]
  conv_rhs => rw [← nsmul_eq_mul,← Finset.sum_const]
  refine sum_le_sum fun j _ => ?_
  rw [← Finset.mul_sum,mul_comm 4 B]
  exact mul_le_mul_of_nonneg_left (per_pair dist_nonneg _ ht step m) hb

end
end CertifiedRoots.DyadicRecovery.Charge
