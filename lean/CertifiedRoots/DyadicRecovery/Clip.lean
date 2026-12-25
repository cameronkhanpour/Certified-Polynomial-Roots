import CertifiedRoots.DyadicRecovery.Descendant

/-!
# From a stored probe to the polynomial used in the shortening proof

The analysis may shrink the two components proportionally. No such
division is required of the solver. It computes only the sum of their
remaining magnitudes. This also handles zero rows and clipping to zero.
-/

namespace CertifiedRoots.DyadicRecovery.Shift

open Finset
noncomputable section

variable {d k i q : ℕ} {a v : ℕ → ℂ} {e : ℝ}

def shrink (v : ℕ → ℂ) (e : ℝ) (i : ℕ) : ℂ :=
  ((clipped (components (v i)) e (32^i) / components (v i) : ℝ):ℂ) * v i

lemma positive_scale {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    components ((t:ℂ)*z) = t*components z := by
  simp [components,abs_mul,abs_of_nonneg ht,mul_add]

lemma scaling (he : 0 ≤ e) (v : ℕ → ℂ) (i : ℕ) :
    components (shrink v e i) = clipped (components (v i)) e (32^i) ∧
    components (v i-shrink v e i) = components (v i)-components (shrink v e i) := by
  let x := components (v i)
  let t := clipped x e (32^i)
  have hx : 0 ≤ x := components_nonneg _
  have ht : 0 ≤ t := le_max_left ..
  have ht' : t ≤ x := by
    have h₁ : 0 ≤ (⌈e/(32:ℝ)^i⌉:ℝ) :=
      (div_nonneg he (by positivity)).trans (Int.le_ceil _)
    exact max_le hx (by linarith)
  have hu : 0 ≤ t/x := div_nonneg ht hx
  have hv : 1-t/x ≥ 0 := by
    rcases hx.eq_or_lt with h|h
    · simp [← h]
    · exact sub_nonneg.mpr ((div_le_one h).mpr ht')
  change components ((↑(t/x):ℂ)*v i) = t ∧ components (v i-(↑(t/x):ℂ)*v i) =
    x-components ((↑(t/x):ℂ)*v i)
  rw [show v i-(↑(t/x):ℂ)*v i = (↑(1-t/x:ℝ):ℂ)*v i by push_cast; ring,
    positive_scale hu,positive_scale hv,sub_mul,one_mul]
  constructor
  · change t/x*x = t
    by_cases h : x = 0
    · have : t = 0 := by linarith
      simp [this]
    exact div_mul_cancel₀ _ h
  · rfl

structure Approx (d k : ℕ) (a v : ℕ → ℂ) (e : ℝ) : Prop where
  count : k ≤ d+1
  pad : ∀ i < d+1, k ≤ i → v i = 0
  close : circle d 32 (fun i => v i-a i) ≤ e
  floors : ∑ i ∈ range k, (32:ℝ)^i ≤ e

lemma Approx.pos (h : Approx d k a v e) : 0 ≤ e :=
  (circle_nonneg d (by norm_num) _).trans h.close

lemma Approx.coefficient (h : Approx d k a v e) (hi : i ∈ range (d+1)) :
    components (shrink v e i) ≤ components (a i) := by
  have he : (components (v i)-components (a i))*32^i ≤ e := by
    have hh := components_add (v i-a i) (a i)
    rw [sub_add_cancel] at hh
    refine (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr hh)
      (show 0 ≤ (32:ℝ)^i by positivity)).trans ?_
    exact (single_le_sum (f:=fun j => components (v j-a j)*32^j)
      (fun _ _ => mul_nonneg (components_nonneg _) (by positivity)) hi).trans h.close
  rw [(scaling h.pos v i).1]
  exact (clip_one (components_nonneg _) (by positivity) he).1

lemma Approx.growth (h : Approx d k a v e) :
    circle d 128 (shrink v e) ≤ circle d 128 a :=
  sum_le_sum fun _ hi => mul_le_mul_of_nonneg_right (h.coefficient hi) (by positivity)

/-- Includes only the k stored entries, even for a zero-padded
input of larger nominal degree. -/
lemma Approx.loss (h : Approx d k a v e) :
    e+circle d 32 (fun j => v j-shrink v e j) ≤ (k+2:ℝ)*e := by
  have he : circle d 32 (fun j => v j-shrink v e j) =
      ∑ j ∈ range k, components (v j-shrink v e j)*32^j := by
    refine (sum_subset (range_mono h.count) ?_).symm
    intro j hj hn
    have hv := h.pad j (mem_range.mp hj) (le_of_not_gt (fun h' => hn (mem_range.mpr h')))
    simp [shrink,hv,components]
  rw [he]
  have hl : ∑ j ∈ range k, components (v j-shrink v e j)*32^j ≤
      ∑ j ∈ range k, (e + (32:ℝ)^j) := by
    refine sum_le_sum fun j _ => ?_
    rw [(scaling h.pos v j).2,(scaling h.pos v j).1]
    exact (clip_one (components_nonneg (v j)) (by positivity)
      (by rw [sub_self,zero_mul]; exact h.pos)).2
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hl
  linarith [h.floors]

lemma Approx.distance (h : Approx d k a v e) :
    circle d 32 (fun j => shrink v e j-a j) ≤ (k+2:ℝ)*e := by
  have hw := CertifiedRoots.DyadicRecovery.Shift.distance (fun j => shrink v e j-a j) (fun j => v j-a j)
    d (by norm_num : (0:ℝ) ≤ 32)
  have he : (fun j => shrink v e j-a j-(v j-a j)) = fun j => -(v j-shrink v e j) := by
    funext j; abel
  rw [he] at hw
  have hh : circle d 32 (fun j => -(v j-shrink v e j)) =
      circle d 32 (fun j => v j-shrink v e j) := by
    simp only [circle,mass,components,Complex.neg_re,Complex.neg_im,abs_neg]
  rw [hh] at hw
  exact hw.trans ((add_le_add h.close le_rfl).trans h.loss)

lemma Approx.kept (h : Approx d k a v e) :
    circle d 1 v ≤ circle d 1 (shrink v e) + (k+2:ℝ)*e := by
  refine (CertifiedRoots.DyadicRecovery.Shift.distance v (shrink v e) d (by norm_num : (0:ℝ) ≤ 1)).trans
    (add_le_add le_rfl ?_)
  refine le_trans ?_ ((le_add_of_nonneg_left h.pos).trans h.loss)
  unfold circle mass
  refine sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) ≤ 32) i) (components_nonneg _)

/-- If a selector drops U after degree q, its derivative keeps q
terms. A counting row keeps q+1 terms. Both satisfy this inequality. -/
theorem Approx.shortened (h : Approx d k a v e) {keep : ℕ} (hq : q ≤ keep) :
    circle d 32 (fun j => (if j < keep then v j else 0)-a j) ≤
      (k+2:ℝ)*e + circle d 128 (shrink v e)/4^q := by
  refine le_trans ?_ (add_le_add h.loss le_rfl)
  refine le_trans ?_ (add_le_add (add_le_add h.close le_rfl) le_rfl)
  unfold circle mass
  rw [sum_div,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have hw : 0 ≤ components (shrink v e j) := components_nonneg _
  have hh : 0 ≤ components (v j-shrink v e j) := components_nonneg _
  dsimp only
  split_ifs with hj
  · exact (le_add_of_nonneg_right (mul_nonneg hh (by positivity))).trans
      (le_add_of_nonneg_right (by positivity))
  have hu : components (0-a j) ≤ components (v j-a j) + components (v j) := by
    have hx := components_add (v j-a j) (-(v j))
    rw [show v j-a j + -(v j) = 0-a j by abel] at hx
    simpa [components] using hx
  have ht : components (shrink v e j)*32^j ≤ components (shrink v e j)*128^j/4^q := by
    rw [le_div_iff₀ (by positivity),mul_assoc,show (128:ℝ) = 32*4 by norm_num,mul_pow]
    have hq' : q ≤ j := by omega
    gcongr
    norm_num
  rw [(scaling h.pos v j).2]
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ (32:ℝ)^j by positivity),ht]

end
end CertifiedRoots.DyadicRecovery.Shift
