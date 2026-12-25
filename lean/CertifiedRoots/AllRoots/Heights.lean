import CertifiedRoots.AllRoots.Output

/-! The tropical heights as the lower envelope of affine majorants.
Only the nonzero coefficients constrain a supporting line. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Tropical
open Finset Polynomial DyadicRecovery.Rows
variable {n j : ℕ} {p q : ℂ[X]} {R x : ℝ}

def largest (n : ℕ) (v : ℕ → ℝ) := (range (n+1)).sup' ⟨0,by simp⟩ v
lemma below (v : ℕ → ℝ) (hj : j ≤ n) : v j ≤ largest n v :=
  le_sup' v (mem_range.mpr (by omega))

lemma largest_le (v : ℕ → ℝ) (h : ∀ i ≤ n, v i ≤ x) : largest n v ≤ x :=
  (sup'_le_iff _ _).mpr fun i hi => h i (Nat.le_of_lt_succ (mem_range.mp hi))

def peak (n : ℕ) (p : ℂ[X]) (R : ℝ) := largest n (wt R p)

lemma peak_pos (h0 : p.coeff 0 ≠ 0) (n : ℕ) (R : ℝ) : 0 < peak n p R :=
  lt_of_lt_of_le (by simpa [wt] using norm_pos_iff.mpr h0) (below (wt R p) (Nat.zero_le n))

lemma member (n j : ℕ) (p : ℂ[X]) (hr : 0 < R) :
    peak n p R / R^j ∈ heights n p j := by
  refine ⟨R,hr,fun i hi => ?_⟩
  rw [div_mul_cancel₀ _ (by positivity)]
  exact below _ hi

lemma exists_height (n j : ℕ) (p : ℂ[X]) : (heights n p j).Nonempty :=
  ⟨_,member n j p one_pos⟩

lemma fixed_le (hj : j ≤ n) (p : ℂ[X]) {v : ℝ} (hv : v ∈ heights n p j) :
    ‖p.coeff j‖ ≤ v := by
  obtain ⟨r,hr,b⟩ := hv
  exact le_of_mul_le_mul_right (b j hj) (pow_pos hr j)

lemma under (hj : j ≤ n) (p : ℂ[X]) : ‖p.coeff j‖ ≤ envelope n p j :=
  le_csInf (exists_height ..) (fun _ => fixed_le hj p)

lemma height_le (hj : j ≤ n) (p : ℂ[X]) (hx : x ∈ heights n p j) :
    envelope n p j ≤ x :=
  csInf_le ⟨‖p.coeff j‖,fun _ h => fixed_le hj p h⟩ hx

lemma positive (h0 : p.coeff 0 ≠ 0) (hn : p.coeff n ≠ 0) (hj : j ≤ n) :
    0 < envelope n p j := by
  refine (lt_min (norm_pos_iff.mpr h0) (norm_pos_iff.mpr hn)).trans_le
    (le_csInf (exists_height ..) ?_)
  rintro x ⟨r,hr,b⟩
  have hx := (norm_nonneg _).trans (fixed_le hj p ⟨r,hr,b⟩)
  rcases le_total r 1 with h|h
  · have z := b 0 (Nat.zero_le _)
    simp only [wt,pow_zero,mul_one] at z
    exact (min_le_left ..).trans (z.trans (mul_le_of_le_one_right hx (pow_le_one₀ hr.le h)))
  · exact (min_le_right ..).trans (le_of_mul_le_mul_right
      ((b n le_rfl).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h hj) hx)) (pow_pos hr n))

theorem leader (hn : p.coeff n ≠ 0) : envelope n p n = ‖p.coeff n‖ := by
  let B := largest n (fun i => ‖p.coeff i‖)
  have h := norm_pos_iff.mpr hn
  let r := B/‖p.coeff n‖
  have hr : 1 ≤ r := (one_le_div h).mpr (below _ le_rfl)
  refine le_antisymm (height_le le_rfl _ ⟨r,zero_lt_one.trans_le hr,?_⟩) (under le_rfl _)
  intro i hi
  rcases hi.eq_or_lt with rfl|lt
  · exact le_rfl
  rw [wt]
  calc
    _ ≤ B*r^i := mul_le_mul_of_nonneg_right (below _ hi) (pow_nonneg (by linarith) _)
    _ = ‖p.coeff n‖*r^(i+1) := by rw [pow_succ',← mul_assoc,mul_div_cancel₀ _ h.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr lt) h.le

def lines (n : ℕ) (p : ℂ[X]) (j : ℕ) := {c : ℝ | ∃ t : ℝ,
  ∀ i ≤ n, p.coeff i ≠ 0 → Real.log ‖p.coeff i‖ ≤ c + ((j:ℝ)-i)*t}

lemma line_iff (n j : ℕ) (p : ℂ[X]) (x : ℝ) :
    x ∈ lines n p j ↔ Real.exp x ∈ heights n p j := by
  have eq (t : ℝ) (i : ℕ) :
      Real.exp (x + ((j:ℝ)-i)*t) = Real.exp x * Real.exp t ^ j / Real.exp t ^ i := by
    rw [sub_mul,← add_sub_assoc,Real.exp_sub,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul]
  constructor
  · rintro ⟨t,h⟩
    refine ⟨Real.exp t,Real.exp_pos _,fun i hi => ?_⟩
    by_cases zero : p.coeff i = 0
    · simp only [wt,zero,norm_zero,zero_mul]; positivity
    have b := (Real.log_le_iff_le_exp (norm_pos_iff.mpr zero)).mp (h i hi zero)
    rw [eq] at b
    exact (le_div_iff₀ (by positivity)).mp b
  · rintro ⟨r,hr,h⟩
    refine ⟨Real.log r,fun i hi nz => ?_⟩
    rw [Real.log_le_iff_le_exp (norm_pos_iff.mpr nz),eq,Real.exp_log hr,le_div_iff₀ (pow_pos hr _)]
    exact h i hi

/-- Proposition 3.1. The logarithmic envelope at `j` is the infimum
over all affine majorants, evaluated at `j`. -/
theorem affine (h0 : p.coeff 0 ≠ 0) (hn : p.coeff n ≠ 0) (hj : j ≤ n) :
    envelope n p j = Real.exp (sInf (lines n p j)) := by
  have hp := positive h0 hn hj
  have image {y} (hy : y ∈ heights n p j) : Real.log y ∈ lines n p j := by
    rwa [line_iff,Real.exp_log (hp.trans_le (height_le hj p hy))]
  have low (y) (hy : y ∈ lines n p j) : Real.log (envelope n p j) ≤ y :=
    (Real.log_le_iff_le_exp hp).mpr (height_le hj p ((line_iff ..).mp hy))
  obtain ⟨y,hy⟩ := exists_height n j p
  have hb : BddBelow (lines n p j) := ⟨_,fun i => low i⟩
  refine le_antisymm ((Real.log_le_iff_le_exp hp).mp
    (le_csInf ⟨_,image hy⟩ low)) (le_csInf (exists_height ..) ?_)
  intro z hz
  exact (Real.exp_le_exp.mpr (csInf_le hb (image hz))).trans_eq
    (Real.exp_log (hp.trans_le (height_le hj p hz)))

end CertifiedRoots.AllRoots.Tropical
