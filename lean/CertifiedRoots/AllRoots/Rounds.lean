import CertifiedRoots.DyadicRecovery.Normalization
import CertifiedRoots.DyadicRecovery.Convert

/-! Fixed-grid Graeffe rows and the propagated error at every round.
Only the power-of-two normalization is chosen, independently of the
locations of the roots. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Traversal.Rounds
open Finset Polynomial DyadicRecovery DyadicRecovery.Graeffe

def size (z : ℂ) := max |z.re| |z.im|
def scale (z : ℂ) : ℝ :=
  if h : 0 < size z then ((2:ℝ)^Classical.choose (exists_mem_Ico_zpow h
    (by norm_num : (1:ℝ) < 2)))⁻¹ else 1

lemma scaled (z : ℂ) (hz : z ≠ 0) :
    0 < scale z ∧ 1 ≤ size (scale z*z) ∧ size (scale z*z) ≤ 2 := by
  have hs : 0 < size z := (mul_pos (by norm_num) (norm_pos_iff.mpr hz)).trans_le
    (components_peak z)
  let k := Classical.choose (exists_mem_Ico_zpow hs (by norm_num : (1:ℝ) < 2))
  have h : size z ∈ Set.Ico ((2:ℝ)^k) (2^(k+1)) := Classical.choose_spec
    (exists_mem_Ico_zpow hs (by norm_num : (1:ℝ) < 2))
  simp only [scale,hs,dite_true]
  change 0 < ((2:ℝ)^k)⁻¹ ∧ _
  have eq : size (↑(((2:ℝ)^k)⁻¹)*z) = ((2:ℝ)^k)⁻¹ * size z := by
    have t : 0 < ((2:ℝ)^k)⁻¹ := by positivity
    simp only [size,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,add_zero,abs_mul,abs_of_pos t,
      mul_max_of_nonneg _ _ t.le]
  rw [eq]
  have hi := h.2
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one] at hi
  exact ⟨by positivity,(le_inv_mul_iff₀ (by positivity)).mpr (by simpa using h.1),
    (inv_mul_le_iff₀ (by positivity)).mpr hi.le⟩

def grid (k : ℕ) (x : ℝ) := (⌊x*2^k⌋:ℝ)/2^k
def quant (d : ℕ) (z : ℂ) : ℂ := ⟨grid (rowBits d) z.re,grid (rowBits d) z.im⟩

lemma floor_err (k : ℕ) (x : ℝ) : |grid k x-x| ≤ 1/2^k := by
  rw [grid,div_sub' (by positivity : (2:ℝ)^k ≠ 0),abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^k)]
  exact div_le_div_of_nonneg_right
    (abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (x*2^k)],by
      linarith [Int.floor_le (x*2^k)]⟩) (by positivity)

lemma mono (k : ℕ) : Monotone (grid k) := by
  intro x y h
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr
    (Int.floor_mono (mul_le_mul_of_nonneg_right h (by positivity)))) (by positivity)

lemma fixed (k : ℕ) (i : ℤ) : grid k i = i := by
  have eq : (i:ℝ)*2^k = (↑(i*2^k:ℤ):ℝ) := by push_cast; rfl
  rw [grid,eq,Int.floor_intCast,← eq,mul_div_cancel_right₀ _ (by positivity)]

lemma low (k : ℕ) {x : ℝ} (h : 1 ≤ |x|) : 1 ≤ |grid k x| := by
  have h1 : grid k 1 = 1 := by simpa using fixed k 1
  have h2 : grid k (-1) = -1 := by simpa using fixed k (-1)
  rcases le_or_gt 1 x with hi|lo
  · exact h1.ge.trans ((mono k hi).trans (le_abs_self _))
  · have hm : x ≤ -1 := by cases le_total 0 x with
                            | inl hx => rw [abs_of_nonneg hx] at h; linarith
                            | inr hx => rw [abs_of_nonpos hx] at h; linarith
    exact le_trans (by linarith [(mono k hm).trans_eq h2]) (neg_le_abs _)

lemma high (k : ℕ) {x : ℝ} (h : |x| ≤ 2) : |grid k x| ≤ 2 := by
  have h1 : grid k 2 = 2 := by simpa using fixed k 2
  have h2 : grid k (-2) = -2 := by simpa using fixed k (-2)
  exact abs_le.mpr ⟨h2.ge.trans (mono k (abs_le.mp h).1),
    (mono k (abs_le.mp h).2).trans_eq h1⟩

lemma round_error (d : ℕ) (x : ℕ → ℂ) :
    weight (fun j => quant d (x j)-x j) d ≤ charge d := by
  unfold weight
  refine (sum_le_card_nsmul _ _ (1/2^rowBits d+1/2^rowBits d)
    (fun j _ => add_le_add (floor_err ..) (floor_err ..))).trans ?_
  rw [card_range,nsmul_eq_mul,charge]; push_cast
  field_simp
  linarith

def rows (d : ℕ) (x : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0 => fun j => quant d (x j)
  | i+1 => fun j => quant d (row (rows d x i) d j)

def err (d : ℕ) (x : ℕ → ℂ) : ℕ → ℝ
  | 0 => charge d
  | i+1 => (2*weight (rows d x i) d + err d x i)*err d x i + charge d

def pass (d : ℕ) (x : ℕ → ℂ) (i : ℕ) :=
  weight (rows d x i) d - components (rows d x i 0) + err d x i < size (rows d x i 0)

theorem gap {d : ℕ} (hd : 1 ≤ d) (x : ℕ → ℂ) (hl : 1 ≤ size (x 0)) (hu : size (x 0) ≤ 2) :
    (∀ i ≤ rounds d, pass d x i → ∀ z : ℂ, ‖z‖ ≤ 1 → (model x d).eval z ≠ 0) ∧
    ((∀ z : ℂ, (model x d).eval z = 0 → 16 ≤ ‖z‖) → pass d x (rounds d)) := by
  have charge_le : charge d ≤ allowance d := by
    have := (small_charges hd le_rfl 0 0).2
    linarith [show 0 ≤ allowance d by unfold allowance; positivity]
  have h0 : 1 ≤ size (rows d x 0 0) := by
    rcases le_max_iff.mp hl with a|b
    · exact le_max_of_le_left (low _ a)
    · exact le_max_of_le_right (low _ b)
  have h1 : size (rows d x 0 0) ≤ 2 :=
    max_le (high _ (max_le_iff.mp hu).1) (high _ (max_le_iff.mp hu).2)
  have h := exclusion_gap hd x (rows d x) (err d x) (round_error d x) charge_le h0 h1
    (fun i _ => add_le_add le_rfl (round_error d (row (rows d x i) d)))
    (fun i _ => add_le_add le_rfl charge_le)
  exact ⟨h.1,fun far => (h.2 far).2⟩

end CertifiedRoots.AllRoots.Traversal.Rounds
