import CertifiedRoots.DyadicRecovery.Convolution
import CertifiedRoots.DyadicRecovery.Taylor

/-!
# Translation errors in the base and multiscale traversals

Work with the actual Taylor coefficient formula. Charge the inherited
error on the retained prefix only. The terms beyond the cutoff are
charged at the exact vector, since adding its approximation error again
would cost an exponential factor over many translations.
-/

namespace CertifiedRoots.DyadicRecovery.Shift

open Finset

noncomputable section

def mass (w : ℕ → ℝ) (d : ℕ) (a : ℕ → ℂ) : ℝ :=
  ∑ i ∈ range (d+1), components (a i)*w i

def row (w : ℕ → ℝ) (d i : ℕ) (x h : ℝ) : ℝ :=
  ∑ j ∈ range (d+1), h^j * x^(i-j) * (i.choose j:ℝ) * w j

variable {x : ℂ} {h r : ℝ} {d i : ℕ}

lemma power (x : ℂ) (i : ℕ) : components (x^i) ≤ (components x)^i := by
  induction i with
  | zero => simp [components]
  | succ i hi =>
    rw [pow_succ,pow_succ]
    exact (components_mul ..).trans (mul_le_mul_of_nonneg_right hi (components_nonneg _))

lemma scalar (t : ℝ) : components (t:ℂ) = |t| := by simp [components]

lemma single (a x : ℂ) (i j : ℕ) (hh : 0 ≤ h) :
    components (a * ((h:ℂ)^j * x^(i-j) * (i.choose j:ℂ))) ≤
    components a * (h^j * components x^(i-j) * (i.choose j:ℝ)) := by
  refine (components_mul ..).trans (mul_le_mul_of_nonneg_left ?_ (components_nonneg _))
  refine (components_mul ..).trans (mul_le_mul ?_ ?_ (components_nonneg _) ?_)
  · refine (components_mul ..).trans
      (mul_le_mul ?_ (power ..) (components_nonneg _) (by positivity))
    rw [← Complex.ofReal_pow,scalar,abs_of_nonneg (by positivity)]
  · rw [← Complex.ofReal_natCast,scalar,abs_of_nonneg (by positivity)]
  · exact mul_nonneg (by positivity) (pow_nonneg (components_nonneg _) _)

lemma transport (a : ℕ → ℂ) (w : ℕ → ℝ) (hh : 0 ≤ h)
    (hw : ∀ j, 0 ≤ w j)
    (hr : ∀ i ≤ d, row w d i (components x) h ≤ w i) :
    mass w d (jet a d x h) ≤ mass w d a := by
  unfold mass
  calc
    _ ≤ ∑ j ∈ range (d+1), ∑ i ∈ range (d+1),
        components (a i) * (h^j * components x^(i-j) * (i.choose j:ℝ) * w j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      unfold jet
      refine (mul_le_mul_of_nonneg_right (components_sum _) (hw j)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_assoc (components (a i))]
      exact mul_le_mul_of_nonneg_right (single _ _ _ _ hh) (hw j)
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hr i (Nat.le_of_lt_succ (mem_range.mp hi)))
        (components_nonneg _)

lemma plain (t : ℝ) (hi : i ≤ d) :
    row (fun j => r^j) d i t h = (h*r+t)^i := by
  unfold row
  rw [← padded_binomial (h*r) t hi]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow]
  ring

theorem contracting (a : ℕ → ℂ) (d : ℕ) (hh : 0 ≤ h) (hr : 0 ≤ r)
    (step : h*r+components x ≤ r) :
    mass (fun j => r^j) d (jet a d x h) ≤ mass (fun j => r^j) d a := by
  refine transport a _ hh (fun j => pow_nonneg hr j) ?_
  intro i hi
  rw [plain _ hi]
  exact pow_le_pow_left₀ (add_nonneg (mul_nonneg hh hr) (components_nonneg _)) step i

/-- The constant in the selector is kept separately. -/
def slope (i : ℕ) : ℝ := if i = 0 then 1 else i*32^i/32

lemma slope_nonneg (i : ℕ) : 0 ≤ slope i := by
  unfold slope
  split <;> positivity

lemma scaled_power {x : ℝ} (hx : 0 ≤ x) (hxr : x ≤ 17) (hi : 0 < i) :
    x^i ≤ 17/32*(32:ℝ)^i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [pow_succ,pow_succ]
  have hw := mul_le_mul (pow_le_pow_left₀ hx (show x ≤ 32 by linarith) j)
    hxr hx (by positivity)
  linarith

lemma slope_row {t : ℝ} (hi : i ≤ d) (ht : 0 ≤ t) (ht' : t ≤ 1/64)
    (hh : 0 ≤ h) (hh' : h ≤ 1/2) :
    row slope d i t h ≤ slope i := by
  by_cases hi0 : i = 0
  · subst i
    unfold row
    rw [Finset.sum_eq_single_of_mem 0 (by simp)]
    · simp
    intro j _ hj
    simp [Nat.choose_eq_zero_of_lt (show 0 < j by omega)]
  have hr : row slope d i t h ≤ t^i + (i:ℝ)/32 * (h*32+t)^i := by
    have ht0 : (∑ j ∈ range (d+1), if j = 0 then t^i else 0) = t^i := by simp
    rw [← plain t hi, ← ht0]
    unfold row
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j = 0
    · subst j
      simp only [slope, ite_true, pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
        mul_one, one_mul]
      exact le_add_of_nonneg_right (by positivity)
    by_cases hji : i < j
    · simp [Nat.choose_eq_zero_of_lt hji,hj]
    simp only [slope,ite_eq_right hj,zero_add]
    calc
      _ ≤ h^j * t^(i-j) * (i.choose j:ℝ) * (i*32^j/32) := by
        gcongr
        omega
      _ = _ := by ring
  have hb : 1 ≤ (i:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi0
  have hm : 32 ≤ (32:ℝ)^i := le_self_pow₀ (by norm_num) hi0
  have hc : t^i ≤ 1/64 := (pow_le_of_le_one ht (by linarith) hi0).trans ht'
  have hs := scaled_power (show 0 ≤ h*32+t by positivity)
    (show h*32+t ≤ 17 by linarith) (show 0 < i by omega)
  apply hr.trans
  rw [slope, ite_eq_right hi0]
  have hprod := mul_le_mul hb hm (by norm_num) (by positivity)
  linarith [mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ i/32 by positivity)]

theorem selector (a : ℕ → ℂ) (d : ℕ) (hh : 0 ≤ h) (hh' : h ≤ 1/2)
    (hx : components x ≤ 1/64) :
    mass slope d (jet a d x h) ≤ mass slope d a :=
  transport a slope hh slope_nonneg (fun _ hi => slope_row hi (components_nonneg x) hx hh hh')

/-- A zero-padded prefix of the shifted approximation is rounded.
The exact tail can be charged without increasing the multiplier on the
previous error, even if some stored trailing coefficients vanish. -/
theorem rounded (w : ℕ → ℝ) (a b v : ℕ → ℂ) (keep : ℕ)
    (hw : ∀ j, 0 ≤ w j) (hh : 0 ≤ h)
    (hc : ∀ i ≤ d, row w d i (components x) h ≤ w i)
    (hz : ∀ j ≤ d, keep ≤ j → v j = 0)
    {f : ℝ} (hf : ∀ j < keep, components (v j - jet b d x h j) ≤ f) :
    mass w d (fun j => v j - jet a d x h j) ≤
      mass w d (fun i => b i - a i) +
        ∑ j ∈ range (d+1), (if j < keep then f else components (jet a d x h j))*w j := by
  refine le_trans ?_ (add_le_add_left (transport (fun i => b i - a i) w hh hw hc) _)
  unfold mass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (hw _)
  by_cases hk : j < keep
  · rw [ite_eq_left hk]
    have he : jet (fun i => b i - a i) d x h j = jet b d x h j - jet a d x h j := by
      simp only [jet,sub_mul,Finset.sum_sub_distrib]
    rw [he]
    convert (components_add (jet b d x h j - jet a d x h j)
      (v j - jet b d x h j)).trans (add_le_add le_rfl (hf j hk)) using 2
    abel
  · change components (v j - jet a d x h j) ≤ _
    rw [ite_eq_right hk,hz j (Nat.le_of_lt_succ (mem_range.mp hj)) (by omega),zero_sub]
    have neg (z : ℂ) : components (-z) = components z := by simp [components]
    rw [neg]
    exact le_add_of_nonneg_left (components_nonneg _)

end
end CertifiedRoots.DyadicRecovery.Shift
