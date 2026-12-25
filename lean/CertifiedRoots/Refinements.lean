import CertifiedRoots.TropicalStage1
import CertifiedRoots.FastStage2

/-!
Selected exact-arithmetic results used in the revised solver.
The C evaluator and the positive tree sums still need floating-point error
bounds to turn a numerical test into a verified enclosure.
-/

namespace CertifiedRoots

open TropicalStage1

/-- Every tilted height above the smaller endpoint has a minimum when
the endpoints coincide. No concavity hypothesis or numerical search is needed. -/
theorem optimal_scale (n : ℕ) (hn : 0 < n) (g : ℕ → ℝ) (s : ℝ) :
    Phi n g ((g 0 - g n) / n) ≤ Phi n g s := by
  let t := (g 0 - g n) / (n : ℝ)
  have he : g n + (n : ℝ) * t = g 0 := by
    dsimp [t]
    field_simp
    ring
  unfold Phi
  change _ - min (g 0) (g n + (n : ℝ) * t) ≤ _
  rw [he, min_self, sub_le_iff_le_add]
  refine Finset.sup'_le _ _ fun k hk => ?_
  have hks := Finset.le_sup' (f := fun j : ℕ => g j + (j : ℝ) * s) hk
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  change g k + (k : ℝ) * t ≤ _
  rcases le_total t s with h | h
  · linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k),
      min_le_left (g 0) (g n + (n : ℝ) * s)]
  · linarith [mul_nonneg (sub_nonneg.mpr hkn) (sub_nonneg.mpr h),
      min_le_right (g 0) (g n + (n : ℝ) * s)]

/-- With the undivided interpolation identity, a single positive row sum
controls both the diagonal and the off-diagonal. Zero weights are allowed. -/
theorem positive_contraction {n : ℕ} (hn : 0 < n)
    (w u r : Fin n → ℂ) (v : Fin n → ℝ) (ρ : ℝ)
    (hu : ∀ i, ‖u i‖ ≤ v i)
    (hid : ∀ i, w i = u i * (1 + ∑ j ∈ Finset.univ.erase i, (w i + w j) / (r i - r j)))
    (hρ : ∀ i, ∑ j ∈ Finset.univ.erase i, (v i + v j) / ‖r i - r j‖ ≤ ρ)
    (hlt : ρ < 1) :
    ∀ i, ‖w i‖ ≤ v i / (1 - ρ) := by
  have hv : ∀ i, 0 ≤ v i := fun i => le_trans (norm_nonneg _) (hu i)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨a, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => ‖w i‖ / v i) hne
  set W := ‖w a‖ / v a
  have hW : 0 ≤ W := div_nonneg (norm_nonneg _) (hv a)
  have hw (i) : ‖w i‖ ≤ W * v i := by
    rcases (hv i).eq_or_lt with h | h
    · have hz : u i = 0 := norm_le_zero_iff.mp (by linarith [hu i])
      rw [hid i, hz, zero_mul, norm_zero, ← h, mul_zero]
    · exact (div_le_iff₀ h).mp (hmax i (Finset.mem_univ _))
  have hbound : W ≤ 1 / (1 - ρ) := by
    rcases (hv a).eq_or_lt with h | h
    · rw [show W = 0 by simp [W, ← h]]
      exact div_nonneg zero_le_one (by linarith)
    have hs : ‖∑ j ∈ Finset.univ.erase a, (w a + w j) / (r a - r j)‖ ≤ W * ρ := by
      refine le_trans (norm_sum_le _ _) (le_trans ?_ (mul_le_mul_of_nonneg_left (hρ a) hW))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_div, ← mul_div_assoc, mul_add]
      exact div_le_div_of_nonneg_right
        (le_trans (norm_add_le _ _) (add_le_add (hw a) (hw j))) (norm_nonneg _)
    have hineq : W ≤ 1 + W * ρ := by
      apply (div_le_iff₀ h).mpr
      rw [hid a, norm_mul, mul_comm (1 + _)]
      gcongr
      · exact hu a
      · exact le_trans (norm_add_le _ _) (by rw [norm_one]; gcongr)
    rw [le_div_iff₀ (by linarith)]
    linarith
  intro i
  calc
    ‖w i‖ ≤ W * v i := hw i
    _ ≤ 1 / (1 - ρ) * v i := mul_le_mul_of_nonneg_right hbound (hv i)
    _ = v i / (1 - ρ) := by ring

/-- One-sided mass in a tilted log-concave sequence, measured relative to
the boundary term, is bounded by the full mass relative to the peak.
One can use any reference index p on the far side of k. -/
theorem mass_side {n k p : ℕ} {g : ℕ → ℝ}
    (hg : IsDiscreteConcave n g) (hk : k ≤ n) (hp : p ≤ n) (J : Finset ℕ)
    (hj : ∀ j ∈ J, j ≤ n)
    (hs : (k ≤ p ∧ ∀ j ∈ J, j ≤ k) ∨ (p ≤ k ∧ ∀ j ∈ J, k ≤ j)) :
    (∑ j ∈ J, Real.exp (g j)) * Real.exp (g p) ≤
      (∑ j ∈ Finset.range (n + 1), Real.exp (g j)) * Real.exp (g k) := by
  have compare (f : ℕ → ℕ) (hi : Set.InjOn f (J : Set ℕ))
      (hn : ∀ j ∈ J, f j ≤ n) (hc : ∀ j ∈ J, g j + g p ≤ g (f j) + g k) :
      (∑ j ∈ J, Real.exp (g j)) * Real.exp (g p) ≤
      (∑ j ∈ Finset.range (n + 1), Real.exp (g j)) * Real.exp (g k) := by
    calc
      _ ≤ (∑ j ∈ J.image f, Real.exp (g j)) * Real.exp (g k) := by
        rw [Finset.sum_image hi, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun j h => ?_
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (hc j h)
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j h
          obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp h
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hn i hi'))
        · exact fun _ _ _ => (Real.exp_pos _).le
  rcases hs with ⟨hkp, hside⟩ | ⟨hpk, hside⟩
  · refine compare (fun j => j + (p-k)) (fun a _ b _ h => Nat.add_right_cancel h) ?_ ?_
    · intro j h
      have := hside j h
      omega
    · intro j h
      have hdiff := concave_diff_shift hg j k (p-k) (hside j h) (by omega)
      rw [show k + (p-k) = p by omega] at hdiff
      linarith
  · refine compare (fun j => j - (k-p)) ?_ ?_ ?_
    · intro i hi j hj' he
      have h1 := hside i hi
      have h2 := hside j hj'
      dsimp at he
      omega
    · intro j h
      exact (Nat.sub_le _ _).trans (hj j h)
    · intro j h
      have h1 := hside j h
      have h2 := hj j h
      have hdiff := concave_diff_shift hg p (j-(k-p)) (k-p) (by omega) (by omega)
      rw [show p + (k-p) = k by omega, show j - (k-p) + (k-p) = j by omega] at hdiff
      linarith

/-- A discrete concave sequence drops at least twice as much after
extending the distance from the peak by a factor of two. -/
theorem double_drop {n p q t : ℕ} {g : ℕ → ℝ}
    (hg : IsDiscreteConcave n g) (hpq : p ≤ q) (hqt : q < t) (ht : t ≤ n)
    (hd : q-p ≤ t-q) (hpeak : ∀ i ≤ n, g i ≤ g p) :
    2 * (g p - g q) ≤ g p - g t := by
  have h1 := concave_diff_shift hg p (t-(q-p)) (q-p) (by omega) (by omega)
  rw [show p + (q-p) = q by omega, show t-(q-p)+(q-p) = t by omega] at h1
  have h2 := concave_diff_shift hg p q (t-(q-p)-q) hpq (by omega)
  rw [show q + (t-(q-p)-q) = t-(q-p) by omega] at h2
  linarith [hpeak (p + (t-(q-p)-q)) (by omega)]

/-- Alias estimates can be closed without assuming an accurate root
list. D bounds the measured errors. α bounds the weighted alias sums. -/
theorem circle_alias_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (a c d : ι → ℂ) (w : ι → ℝ) (A : ι → Finset ι) (r : ι → ι → ℂ)
    (D α : ℝ) (hw : ∀ i, 0 < w i) (ha : ∀ i, ‖a i‖ ≤ 3 * w i)
    (hd : ∀ i, ‖d i - a i‖ ≤ D * w i)
    (hid : ∀ i, d i = c i + ∑ j ∈ A i, c j * r i j)
    (halias : ∀ i, ∑ j ∈ A i, w j * ‖r i j‖ ≤ α * w i)
    (hα : α < 1) :
    ∀ i, ‖c i - a i‖ / w i ≤ (D + 3*α)/(1-α) := by
  obtain ⟨k, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖c i - a i‖ / w i) Finset.univ_nonempty
  set E := ‖c k - a k‖ / w k
  have hE : 0 ≤ E := div_nonneg (norm_nonneg _) (hw k).le
  have hc (i : ι) : ‖c i‖ ≤ (3+E) * w i := by
    have he : ‖c i - a i‖ ≤ E * w i :=
      (div_le_iff₀ (hw i)).mp (hmax i (Finset.mem_univ i))
    calc
      _ ≤ ‖c i - a i‖ + ‖a i‖ := by simpa using norm_add_le (c i - a i) (a i)
      _ ≤ _ := by linarith [ha i]
  have hs : ‖∑ j ∈ A k, c j * r k j‖ ≤ (3 + E) * (α * w k) := by
    refine le_trans (norm_sum_le _ _) (le_trans ?_ (mul_le_mul_of_nonneg_left
      (halias k) (by linarith)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc j) (norm_nonneg _)
  have he : E ≤ D + (3 + E)*α := by
    apply (div_le_iff₀ (hw k)).mpr
    calc
      _ = ‖(d k - a k) - ∑ j ∈ A k, c j * r k j‖ := by rw [hid k]; congr 1; abel
      _ ≤ _ := by
        apply le_trans (norm_sub_le _ _)
        linarith [hd k]
  intro i
  refine le_trans (hmax i (Finset.mem_univ _)) ?_
  change E ≤ _
  rw [le_div_iff₀ (by linarith)]
  linarith

open FastStage2

/-- Recover the undivided identity from the existing interpolation
lemma. The same positive row sum excludes its zero denominator. -/
theorem positive_from_interpolation {n : ℕ} (hn : 0 < n)
    (an : ℂ) (r : Fin n → ℂ) (hdist : Function.Injective r) (han : an ≠ 0)
    (p : Polynomial ℂ) (w : Fin n → ℂ) (v : Fin n → ℝ) (ρ : ℝ)
    (hlag : p - prodPoly an r = ∑ j : Fin n, Polynomial.C (w j) * lagrangeQ an r j)
    (hdp : ∀ i, (Polynomial.derivative p).eval (r i) ≠ 0)
    (hu : ∀ i, ‖p.eval (r i) / (Polynomial.derivative p).eval (r i)‖ ≤ v i)
    (hρ : ∀ i, ∑ j ∈ Finset.univ.erase i, (v i + v j) / ‖r i - r j‖ ≤ ρ)
    (hlt : ρ < 1) :
    ∀ i, ‖w i‖ ≤ v i / (1 - ρ) := by
  let u := fun i => p.eval (r i) / (Polynomial.derivative p).eval (r i)
  refine positive_contraction hn w u r v ρ hu ?_ hρ hlt
  intro i
  let J := Finset.univ.erase i
  let S := ∑ j ∈ J, (r i - r j)⁻¹
  have hs : ‖u i * S‖ ≤ ρ := by
    rw [norm_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le J _) (norm_nonneg (u i))) ?_
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum ?_) (hρ i)
    intro j _
    rw [norm_inv, ← div_eq_mul_inv]
    have hv : 0 ≤ v j := (norm_nonneg _).trans (hu j)
    exact div_le_div_of_nonneg_right ((hu i).trans (le_add_of_nonneg_right hv)) (norm_nonneg _)
  have hne : 1 - u i * S ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, norm_one] at hs
    linarith
  have hw := weierstrass_aberth_identity an r hdist han p w hlag i (hdp i) hne
  change w i = u i / (1 - u i * S) * (1 + ∑ j ∈ J, w j / (r i - r j)) at hw
  rw [div_mul_eq_mul_div, eq_div_iff hne] at hw
  have hsum : (∑ j ∈ J, (w i + w j) / (r i - r j)) =
      w i * S + ∑ j ∈ J, w j / (r i - r j) := by
    simp only [add_mul, Finset.sum_add_distrib, div_eq_mul_inv, S, Finset.mul_sum]
  rw [hsum]
  linear_combination hw

/-- Envelope estimate for synthetic division. The hypothesis on g places
a bound on the coefficients of p after tilting by the modulus of z.
The right side uses the mass of the tilted envelope. -/
theorem tilted_division {n k peak : ℕ} {g : ℕ → ℝ}
    (hg : IsDiscreteConcave n g) (hk : k < n) (hp : peak ≤ n)
    (p q : Polynomial ℂ) (z : ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hpoly : p = (Polynomial.X - Polynomial.C z) * q) (hdeg : q.coeff n = 0)
    (hsize : ∀ j ≤ n, ‖p.coeff j‖ * ‖z‖^j ≤ C * Real.exp (g j)) :
    ‖q.coeff k‖ * ‖z‖^(k+1) * Real.exp (g peak) ≤
      C * (∑ j ∈ Finset.range (n + 1), Real.exp (g j)) * Real.exp (g k) := by
  let b := fun i => ‖q.coeff i‖ * ‖z‖^(i+1)
  let a := fun i => ‖p.coeff i‖ * ‖z‖^i
  let T := fun i => ∑ j ∈ Finset.range (i+1), a j
  have hrec (j : ℕ) : p.coeff (j+1) = q.coeff j - z * q.coeff (j+1) := by
    simp [hpoly, sub_mul]
  have hlo (i : ℕ) : b i ≤ T i := by
    induction i with
    | zero =>
      have h0 : p.coeff 0 = -z * q.coeff 0 := by simp [hpoly, sub_mul]
      simp [T, a, b, h0, mul_comm]
    | succ i ih =>
      have hne := norm_sub_le (q.coeff i) (p.coeff (i+1))
      rw [show q.coeff i - p.coeff (i+1) = z * q.coeff (i+1) by rw [hrec]; abel,
        norm_mul] at hne
      have hb : b (i+1) ≤ b i + a (i+1) := by
        dsimp [a, b]
        rw [pow_succ ‖z‖ (i+1)]
        nlinarith [mul_le_mul_of_nonneg_right hne (pow_nonneg (norm_nonneg z) (i+1))]
      exact hb.trans (by unfold T at *; rw [Finset.sum_range_succ _ (i+1)]; gcongr)
  have hhi (i : ℕ) (hi : i ≤ n) : b i + T i ≤ T n := by
    induction hi using Nat.decreasingInduction with
    | self => simp [b, hdeg]
    | of_succ i hi ih =>
      have hne := norm_add_le (p.coeff (i+1)) (z * q.coeff (i+1))
      rw [show p.coeff (i+1) + z * q.coeff (i+1) = q.coeff i by rw [hrec]; abel,
        norm_mul] at hne
      have hb : b i ≤ a (i+1) + b (i+1) := by
        dsimp [a, b]
        rw [pow_succ ‖z‖ (i+1)]
        nlinarith [mul_le_mul_of_nonneg_right hne (pow_nonneg (norm_nonneg z) (i+1))]
      have ht : T (i+1) = T i + a (i+1) := Finset.sum_range_succ _ _
      linarith
  have bridge (J : Finset ℕ) (hj : ∀ j ∈ J, j ≤ n)
      (hs : (k ≤ peak ∧ ∀ j ∈ J, j ≤ k) ∨ (peak ≤ k ∧ ∀ j ∈ J, k ≤ j))
      (hb : b k ≤ ∑ j ∈ J, a j) :
      b k * Real.exp (g peak) ≤
        C * (∑ j ∈ Finset.range (n+1), Real.exp (g j)) * Real.exp (g k) := by
    have hmass := mass_side hg hk.le hp J hj hs
    have ha : b k ≤ C * ∑ j ∈ J, Real.exp (g j) := by
      rw [Finset.mul_sum]
      exact hb.trans (Finset.sum_le_sum fun j h => hsize j (hj j h))
    calc
      _ ≤ (C * ∑ j ∈ J, Real.exp (g j)) * Real.exp (g peak) :=
        mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le
      _ ≤ _ := by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hmass hC
  rcases le_total k peak with h|h
  · exact bridge (Finset.range (k+1)) (fun j hj => by simp at hj; omega)
      (Or.inl ⟨h, fun j hj => by simp at hj; omega⟩) (hlo k)
  · apply bridge (Finset.range (n+1) \ Finset.range (k+1))
    · intro j hj
      simp at hj
      omega
    · exact Or.inr ⟨h, fun j hj => by simp at hj; omega⟩
    · have hsub : Finset.range (k+1) ⊆ Finset.range (n+1) := Finset.range_mono (by omega)
      rw [Finset.sum_sdiff_eq_sub hsub]
      exact le_sub_iff_add_le.mpr (hhi k hk.le)

/-- If the terms outside K inject back into the same side J with
a factor of decay c, bound the whole side by a geometric sum. -/
private lemma side_decay (J K : Finset ℕ) (f : ℕ → ℝ) (m : ℕ → ℕ)
    (A c : ℝ) (hc : 0 ≤ c) (hf : ∀ i, 0 ≤ f i)
    (hK : K ⊆ J) (hmax : ∀ i ∈ K, f i ≤ A)
    (hm : ∀ i ∈ J \ K, m i ∈ J) (hinj : Set.InjOn m (↑(J \ K) : Set ℕ))
    (hstep : ∀ i ∈ J \ K, f i ≤ c * f (m i)) :
    (1-c) * (∑ i ∈ J, f i) ≤ K.card * A := by
  have hsmall : ∑ i ∈ K, f i ≤ K.card * A := by
    simpa using (Finset.sum_le_sum hmax)
  have htail : ∑ i ∈ J \ K, f i ≤ c * ∑ i ∈ J, f i := by
    refine le_trans (Finset.sum_le_sum hstep) ?_
    rw [← Finset.mul_sum, ← Finset.sum_image hinj]
    apply mul_le_mul_of_nonneg_left _ hc
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact hm i hi
    · exact fun i _ _ => hf i
  linarith [Finset.sum_sdiff hK (f := f)]

/-- **Geometric tilted-mass bound.** Keep an interval containing a
peak. Beyond each end the log-height has dropped by at least B. A
block as long as the retained part of that side gives a further
factor exp(-B) in the tail. The center is counted once. -/
theorem geometric_mass {n l p u : ℕ} {B : ℝ} {g : ℕ → ℝ}
    (hg : IsDiscreteConcave n g) (hB : 0 < B)
    (hl : l ≤ p) (hp : p ≤ u) (hu : u ≤ n)
    (hpeak : ∀ i ≤ n, g i ≤ g p)
    (hleft : 0 < l → g (l-1) ≤ g p - B)
    (hright : u < n → g (u+1) ≤ g p - B) :
    ∑ j ∈ Finset.range (n+1), Real.exp (g j) ≤
      (((u-l+2 : ℕ) : ℝ)/(1-Real.exp (-B)) - 1) * Real.exp (g p) := by
  let F := fun i => Real.exp (g i)
  let L := Finset.Icc 0 p
  let R := Finset.Icc p n
  let K := Finset.Icc l p
  let T := Finset.Icc p u
  have hL : (1-Real.exp (-B)) * (∑ j ∈ L, F j) ≤ K.card * F p := by
    refine side_decay L K F (fun i => i+(p-l+1)) _ _ (Real.exp_pos _).le
      (fun i => (Real.exp_pos _).le) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp [K, L] at *
      omega
    · intro j hj
      exact Real.exp_le_exp.mpr (hpeak j (by simp [K] at hj; omega))
    · intro j hj
      simp [K, L] at hj ⊢
      omega
    · exact fun _ _ _ _ h => Nat.add_right_cancel h
    · intro j hj
      simp [K, L] at hj
      have h := concave_diff_shift hg j (l-1) (p-l+1) (by omega) (by omega)
      rw [show l-1+(p-l+1) = p by omega] at h
      unfold F
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hleft (by omega)])
  have hR : (1-Real.exp (-B)) * (∑ j ∈ R, F j) ≤ T.card * F p := by
    refine side_decay R T F (fun i => i-(u-p+1)) _ _ (Real.exp_pos _).le
      (fun i => (Real.exp_pos _).le) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp [T, R] at hj ⊢
      omega
    · intro j hj
      exact Real.exp_le_exp.mpr (hpeak j (by simp [T] at hj; omega))
    · intro j hj
      simp [T, R] at hj ⊢
      omega
    · intro i hi j hj he
      simp [T, R] at hi hj
      dsimp at he
      omega
    · intro j hj
      simp [T, R] at hj
      have h := concave_diff_shift hg p (j-(u-p+1)) (u-p+1) (by omega) (by omega)
      rw [show p+(u-p+1) = u+1 by omega, show j-(u-p+1)+(u-p+1) = j by omega] at h
      unfold F
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hright (by omega)])
  have hu' : L ∪ R = Finset.range (n+1) := by
    ext j
    simp [L, R]
    omega
  have hi : L ∩ R = {p} := by
    ext j
    simp [L, R]
    omega
  have hs : (∑ i ∈ L ∪ R, F i) + (∑ i ∈ L ∩ R, F i) =
      (∑ i ∈ L, F i) + (∑ i ∈ R, F i) := Finset.sum_union_inter
  rw [hu', hi, Finset.sum_singleton] at hs
  have hcard : K.card + T.card = u-l+2 := by
    simp [K, T, Nat.card_Icc]
    omega
  have hc : 0 < 1-Real.exp (-B) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rw [sub_mul, one_mul, div_mul_eq_mul_div, le_sub_iff_add_le, le_div_iff₀ hc, ← hcard,
      Nat.cast_add]
  change ((∑ j ∈ Finset.range (n+1), F j) + F p) * _ ≤ _ * F p
  rw [hs]
  linarith

/-- A reciprocal Ehrlich–Aberth correction with one missing root.
Here g is the computed logarithmic derivative minus the computed
interaction sum. The error can include inaccuracies in the other
roots and in both evaluations. No lower bound on p' is needed. -/
theorem reciprocal_step {z ζ g : ℂ} {E : ℝ} (h : z ≠ ζ)
    (he : ‖g - 1 / (z - ζ)‖ ≤ E) (hs : ‖z - ζ‖ * E < 1) :
    g ≠ 0 ∧ ‖z - 1 / g - ζ‖ ≤ ‖z - ζ‖ ^ 2 * E / (1 - ‖z - ζ‖ * E) := by
  have hd := sub_ne_zero.mpr h
  have hD := norm_pos_iff.mpr hd
  have hE : 0 ≤ E := le_trans (norm_nonneg _) he
  have h₁ : ‖(z - ζ) * g - 1‖ ≤ ‖z - ζ‖ * E := calc
    _ = ‖(z - ζ) * (g - 1 / (z - ζ))‖ := by
      rw [mul_sub, mul_one_div, div_self hd]
    _ ≤ _ := by rw [norm_mul]; gcongr
  have h₂ : 1 - ‖z - ζ‖ * E ≤ ‖z - ζ‖ * ‖g‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) ((z - ζ) * g)
    rw [norm_one, norm_mul, norm_sub_rev (1 : ℂ) ((z - ζ) * g)] at htri
    linarith
  have hg₀ : 0 < ‖g‖ := pos_of_mul_pos_right (lt_of_lt_of_le (sub_pos.mpr hs) h₂) hD.le
  have hg := norm_pos_iff.mp hg₀
  refine ⟨hg, ?_⟩
  rw [show z - 1 / g - ζ = ((z - ζ) * g - 1) / g by field_simp; ring, norm_div,
      div_le_div_iff₀ hg₀ (sub_pos.mpr hs)]
  calc
    _ ≤ (‖z - ζ‖ * E) * (‖z - ζ‖ * ‖g‖) :=
      mul_le_mul h₁ h₂ (sub_pos.mpr hs).le (by positivity)
    _ = _ := by ring

/-- Componentwise position errors imply an error bound on the
logarithmic derivative of a product, with repeated roots allowed. -/
theorem reciprocal_sum {n : ℕ} {z : ℂ} {w r : Fin n → ℂ}
    (hw : ∀ i, z ≠ w i) (hr : ∀ i, z ≠ r i) :
    ‖(∑ i, 1 / (z - w i)) - ∑ i, 1 / (z - r i)‖ ≤
      ∑ i, ‖w i - r i‖ / (‖z - w i‖ * ‖z - r i‖) := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [show 1 / (z - w i) - 1 / (z - r i) =
        (w i - r i) / ((z - w i) * (z - r i)) by
      have ha := sub_ne_zero.mpr (hw i)
      have hb := sub_ne_zero.mpr (hr i)
      field_simp
      ring, norm_div, norm_mul]

end CertifiedRoots
