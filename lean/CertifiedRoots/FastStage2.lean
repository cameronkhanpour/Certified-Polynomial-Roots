import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic
import CertifiedRoots.TropicalStage1

/-!
# Annular evaluation and Ehrlich–Aberth corrections

The root product `prodPoly` is the polynomial Q in equation (1.1) of
*Computing all roots of a polynomial*. The shell estimates and interpolation
bounds below are auxiliary results. Their names identify the hypotheses
and conclusions used here.

* `universal_annular_shell_bound` counts active indices on disjoint intervals.
  `decoupled_area_packing_shell_bound` bounds the slice widths for a sweep
  satisfying the step, intersection and strip conditions.
* `weierstrass_aberth_identity` relates interpolation weights to an Aberth
  correction. `weierstrass_contraction_bound` controls the weights under a
  row sum bound. `synthetic_div_coeff_bound` and `parseval_dft_q_norm_bound`
  give separate estimates for polynomial quotients.
* `lagrange_aberth_certificate_l1_l2` and `lagrange_aberth_certificate`
  convert assumed norm inequalities into coefficient error bounds.

For Lemma 3.3 (sparse coefficients), see `AllRoots.sparse_test` in
`AllRoots/Sparse.lean`. For Theorem 3.2 (simultaneous disk transfer),
see `AllRoots.disk_transfer` in `AllRoots/Disks.lean`.
-/

namespace CertifiedRoots.FastStage2

open Real Complex BigOperators Finset MeasureTheory Polynomial CertifiedRoots.TropicalStage1
open scoped Classical

/-! ## Counting active indices on disjoint annular intervals -/

/-- Active index set `I_B(s) = {k ∈ {0..n} : g(k) + k*s ≥ max_{0≤r≤n}(g(r) + r*s) - B}`. -/
noncomputable def activeSet (n : ℕ) (g : ℕ → ℝ) (B s : ℝ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun k =>
    ∀ r ∈ Finset.range (n + 1), g r + (r : ℝ) * s - B ≤ g k + (k : ℝ) * s

lemma mem_activeSet {n : ℕ} {g : ℕ → ℝ} {B s : ℝ} {k : ℕ} :
    k ∈ activeSet n g B s ↔
      k ∈ Finset.range (n + 1) ∧
      ∀ r ∈ Finset.range (n + 1), g r + (r : ℝ) * s - B ≤ g k + (k : ℝ) * s := by
  unfold activeSet; simp

/-- Active support count `L_B(s) = |I_B(s)|`. -/
noncomputable def activeCard (n : ℕ) (g : ℕ → ℝ) (B s : ℝ) : ℕ :=
  (activeSet n g B s).card

/-- Pairwise membership interval: if `k₁ < k₂` both lie in `I_B(s)`, then `s` lies in
`[(g k₁ - g k₂ - B) / (k₂ - k₁), (g k₁ - g k₂ + B) / (k₂ - k₁)]`. -/
lemma pair_mem_activeSet_Icc {n k₁ k₂ : ℕ} {g : ℕ → ℝ} {B s : ℝ}
    (hk₁ : k₁ < k₂) (hk₂ : k₂ ≤ n)
    (h1 : k₁ ∈ activeSet n g B s) (h2 : k₂ ∈ activeSet n g B s) :
    s ∈ Set.Icc ((g k₁ - g k₂ - B) / ((k₂ - k₁ : ℕ) : ℝ))
                ((g k₁ - g k₂ + B) / ((k₂ - k₁ : ℕ) : ℝ)) := by
  simp only [activeSet, Finset.mem_filter, Finset.mem_range] at h1 h2
  have hd_pos : (0 : ℝ) < ((k₂ - k₁ : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hk₁
  have h12 := h1.2 k₂ (by omega)
  have h21 := h2.2 k₁ (by omega)
  have hcast : ((k₂ - k₁ : ℕ) : ℝ) = (k₂ : ℝ) - (k₁ : ℝ) := Nat.cast_sub (le_of_lt hk₁)
  constructor
  · rw [div_le_iff₀ hd_pos, hcast]; linarith
  · rw [le_div_iff₀ hd_pos, hcast]; linarith

/-- Pairwise Lebesgue measure bound:
`volume {s ∈ ℝ | k₁ ∈ I_B(s) ∧ k₂ ∈ I_B(s)} ≤ ENNReal.ofReal (2 * B / (k₂ - k₁))`. -/
lemma volume_pair_activeSet_le {n k₁ k₂ : ℕ} {g : ℕ → ℝ} {B : ℝ}
    (_hB : 0 ≤ B) (hk₁ : k₁ < k₂) (hk₂ : k₂ ≤ n) :
    volume {s : ℝ | k₁ ∈ activeSet n g B s ∧ k₂ ∈ activeSet n g B s} ≤
      ENNReal.ofReal (2 * B / ((k₂ - k₁ : ℕ) : ℝ)) := by
  have hsub : {s : ℝ | k₁ ∈ activeSet n g B s ∧ k₂ ∈ activeSet n g B s} ⊆
      Set.Icc ((g k₁ - g k₂ - B) / ((k₂ - k₁ : ℕ) : ℝ))
              ((g k₁ - g k₂ + B) / ((k₂ - k₁ : ℕ) : ℝ)) := fun s ⟨h1, h2⟩ =>
    pair_mem_activeSet_Icc hk₁ hk₂ h1 h2
  calc volume {s : ℝ | k₁ ∈ activeSet n g B s ∧ k₂ ∈ activeSet n g B s}
      ≤ volume (Set.Icc ((g k₁ - g k₂ - B) / ((k₂ - k₁ : ℕ) : ℝ))
                        ((g k₁ - g k₂ + B) / ((k₂ - k₁ : ℕ) : ℝ))) := measure_mono hsub
    _ = ENNReal.ofReal ((g k₁ - g k₂ + B) / ((k₂ - k₁ : ℕ) : ℝ) -
                        (g k₁ - g k₂ - B) / ((k₂ - k₁ : ℕ) : ℝ)) := Real.volume_Icc
    _ = ENNReal.ofReal (2 * B / ((k₂ - k₁ : ℕ) : ℝ)) := by
        congr 1; ring

/-- Key concavity lemma (contiguity of `I_B(s)`):
Because `k ↦ g(k) + k*s` is discrete concave on `[0, n]`, if `k₁ ≤ k ≤ k₂` and
`k₁, k₂ ∈ I_B(s)`, then `k ∈ I_B(s)`! -/
lemma activeSet_convex {n : ℕ} {g : ℕ → ℝ} {B s : ℝ}
    (hg : IsDiscreteConcave n g) {k₁ k k₂ : ℕ}
    (h1 : k₁ ∈ activeSet n g B s) (h2 : k₂ ∈ activeSet n g B s)
    (hle1 : k₁ ≤ k) (hle2 : k ≤ k₂) :
    k ∈ activeSet n g B s := by
  simp only [activeSet, Finset.mem_filter, Finset.mem_range] at h1 h2 ⊢
  refine ⟨by omega, fun r hr => ?_⟩
  -- For concave f(j) = g(j) + j*s, min(f(k₁), f(k₂)) ≤ f(k).
  -- Proof: (k₂ - k)*(f(k) - f(k₁)) ≥ (k - k₁)*(f(k₂) - f(k)) by concave_diff_shift.
  have h1r := h1.2 r hr
  have h2r := h2.2 r hr
  by_cases heq1 : k₁ = k
  · subst heq1; exact h1r
  by_cases heq2 : k = k₂
  · subst heq2; exact h2r
  -- Compare average slopes: (g k - g k₁)/(k - k₁) ≥ (g k₂ - g k)/(k₂ - k)
  -- Since for every step i ∈ [k₁, k-1] and j ∈ [k, k₂-1], g(j+1)-g(j) ≤ g(i+1)-g(i).
  have hslope : ((k₂ - k : ℕ) : ℝ) * (g k - g k₁) ≥ ((k - k₁ : ℕ) : ℝ) * (g k₂ - g k) := by
    have hstep_le : ∀ i j, k₁ ≤ i → i < k → k ≤ j → j < k₂ →
        g (j + 1) - g j ≤ g (i + 1) - g i := by
      intro i j _ _ _ _
      exact concave_diff_shift hg i j 1 (by omega) (by omega)
    -- Let m = g(k) - g(k - 1). Every left step ≥ m and every right step ≤ m!
    let m : ℝ := g k - g (k - 1)
    have hL := concave_left_slope hg (by omega) (by omega) (le_refl m) k₁ k hle1 (le_refl k)
    have hR_step : g (k + 1) - g k ≤ m := by
      have h := hg (k - 1) (by omega)
      have e1 : k - 1 + 2 = k + 1 := by omega
      have e2 : k - 1 + 1 = k := by omega
      rw [e1, e2] at h; exact h
    have hR := concave_right_slope hg (by omega) hR_step k k₂ (le_refl k) hle2 (by omega)
    have hpos1 : (0 : ℝ) ≤ ((k - k₁ : ℕ) : ℝ) := Nat.cast_nonneg _
    have hpos2 : (0 : ℝ) ≤ ((k₂ - k : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hc1 : ((k - k₁ : ℕ) : ℝ) = (k : ℝ) - (k₁ : ℝ) := Nat.cast_sub hle1
  have hc2 : ((k₂ - k : ℕ) : ℝ) = (k₂ : ℝ) - (k : ℝ) := Nat.cast_sub hle2
  rw [hc1, hc2] at hslope
  have hpos1 : (0 : ℝ) < (k : ℝ) - (k₁ : ℝ) := by
    rw [← hc1]; exact_mod_cast Nat.sub_pos_of_lt (by omega)
  have hpos2 : (0 : ℝ) < (k₂ : ℝ) - (k : ℝ) := by
    rw [← hc2]; exact_mod_cast Nat.sub_pos_of_lt (by omega)
  -- Linear combination of h1r (weight k₂ - k) and h2r (weight k - k₁)
  nlinarith

/-- Let `L` be the number of active indices at `s₀`. For a discretely
concave envelope and `B ≥ 1`, increasing the slope by at most `1/L`
keeps each of these indices active at cutoff `B + 1`. -/
lemma activeSet_shift_subset {n : ℕ} {g : ℕ → ℝ} {B s₀ s : ℝ}
    (hg : IsDiscreteConcave n g) (hB : 1 ≤ B)
    (hne : (activeSet n g B s₀).Nonempty)
    (hs_lo : s₀ ≤ s) (hs_hi : s ≤ s₀ + 1 / (activeCard n g B s₀ : ℝ)) :
    activeSet n g B s₀ ⊆ activeSet n g (B + 1) s := by
  set I := activeSet n g B s₀
  set L := activeCard n g B s₀
  have hLpos : 0 < L := Finset.card_pos.mpr hne
  have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
  let kmin := I.min' hne
  let kmax := I.max' hne
  have hkmin_mem : kmin ∈ I := Finset.min'_mem I hne
  have hkmax_mem : kmax ∈ I := Finset.max'_mem I hne
  -- Since I is contiguous [kmin, kmax], its cardinality is kmax - kmin + 1, so kmax - kmin < L!
  have hsub_Icc : Finset.Icc kmin kmax ⊆ I := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact activeSet_convex hg hkmin_mem hkmax_mem hk.1 hk.2
  have hspan : kmax - kmin + 1 ≤ L := by
    have hcard := Finset.card_le_card hsub_Icc
    rw [Nat.card_Icc] at hcard
    change kmax + 1 - kmin ≤ L at hcard
    have hle : kmin ≤ kmax := Finset.min'_le I kmax hkmax_mem
    omega
  have hδ_lo : 0 ≤ s - s₀ := by linarith
  have hδ_hi : s - s₀ ≤ 1 / (L : ℝ) := by linarith
  -- Obtain a global maximizer k* of g(r) + r*s₀ on [0, n]
  have hrne : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  obtain ⟨kstar, hkstar_mem, hkstar_max⟩ :=
    Finset.exists_max_image (Finset.range (n + 1)) (fun r => g r + (r : ℝ) * s₀) hrne
  have hkstar_in_I : kstar ∈ I := by
    simp only [I, activeSet, Finset.mem_filter]
    exact ⟨hkstar_mem, fun r hr => by linarith [hkstar_max r hr]⟩
  have hkstar_le : kstar ≤ kmax := Finset.le_max' I kstar hkstar_in_I
  have hkstar_ge : kmin ≤ kstar := Finset.min'_le I kstar hkstar_in_I
  intro k hk
  have hk_range : k ∈ Finset.range (n + 1) := (mem_activeSet.mp hk).1
  have hk_ge_min : kmin ≤ k := Finset.min'_le I k hk
  have hk_le_max : k ≤ kmax := Finset.le_max' I k hk
  rw [mem_activeSet]
  refine ⟨hk_range, fun r hr => ?_⟩
  by_cases hr_le : r ≤ kmax
  · -- Case 1: r ≤ kmax, so r - k ≤ kmax - kmin < L, hence (r - k)(s - s₀) ≤ 1!
    have hbase := (mem_activeSet.mp hk).2 r hr
    have hdiff_le : (r : ℝ) - (k : ℝ) ≤ (L : ℝ) := by
      have : r ≤ k + L := by omega
      have hcast : (r : ℝ) ≤ (k : ℝ) + (L : ℝ) := by exact_mod_cast this
      linarith
    have hshift : ((r : ℝ) - (k : ℝ)) * (s - s₀) ≤ 1 := by
      calc ((r : ℝ) - (k : ℝ)) * (s - s₀)
          ≤ (L : ℝ) * (1 / (L : ℝ)) := by
            by_cases hrk : (r : ℝ) - (k : ℝ) ≥ 0
            · exact mul_le_mul hdiff_le hδ_hi hδ_lo (le_of_lt hLposR)
            · have : ((r : ℝ) - (k : ℝ)) * (s - s₀) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (by linarith) hδ_lo
              have : (0 : ℝ) ≤ (L : ℝ) * (1 / (L : ℝ)) := by positivity
              linarith
        _ = 1 := mul_one_div_cancel (ne_of_gt hLposR)
    linarith
  · -- Case 2: r > kmax, so kmax + 1 ≤ r ≤ n and kmax + 1 ∉ I!
    have hr_gt : kmax + 1 ≤ r := by omega
    have hr_n : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hkm1_notin : kmax + 1 ∉ I := fun hmem => by
      have := Finset.le_max' I (kmax + 1) hmem; omega
    -- Therefore g(kmax+1) + (kmax+1)*s₀ < g(k*) + k* * s₀ - B
    have hdrop : g (kmax + 1) + ((kmax + 1 : ℕ) : ℝ) * s₀ < g kstar + (kstar : ℝ) * s₀ - B := by
      by_contra hge
      push Not at hge
      apply hkm1_notin
      simp only [I, activeSet, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, fun r' hr' => ?_⟩
      linarith [hkstar_max r' (Finset.mem_range.mpr hr')]
    -- By concavity, the unit step right of kmax is ≤ (g(kmax+1) - g(k*)) / (kmax+1 - k*)
    have hstep_r : g (kmax + 1) - g kmax ≤ -s₀ - B / (L : ℝ) := by
      have hd_pos : 1 ≤ kmax + 1 - kstar := by omega
      have hd_le_L : kmax + 1 - kstar ≤ L := by omega
      have hconc := concave_left_slope hg (by omega) (by omega)
        (le_refl (g (kmax + 1) - g kmax)) kstar (kmax + 1) (by omega) (le_refl _)
      have hcast_d : ((kmax + 1 - kstar : ℕ) : ℝ) = ((kmax + 1 : ℕ) : ℝ) - (kstar : ℝ) :=
        Nat.cast_sub (by omega)
      have hd_R_pos : (0 : ℝ) < ((kmax + 1 - kstar : ℕ) : ℝ) := by exact_mod_cast hd_pos
      have hd_R_le : ((kmax + 1 - kstar : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hd_le_L
      -- From hconc: d * (g(kmax+1) - g kmax) ≤ g(kmax+1) - g kstar < -d*s₀ - B
      have hlt : ((kmax + 1 - kstar : ℕ) : ℝ) * (g (kmax + 1) - g kmax + s₀) < -B := by
        rw [hcast_d] at hconc ⊢
        linarith
      have hdiv : g (kmax + 1) - g kmax + s₀ < -(B / ((kmax + 1 - kstar : ℕ) : ℝ)) := by
        rw [← neg_div]
        exact (lt_div_iff₀ hd_R_pos).mpr (by linarith)
      have hBL : -(B / ((kmax + 1 - kstar : ℕ) : ℝ)) ≤ -(B / (L : ℝ)) := by
        rw [neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by linarith) hd_R_pos hd_R_le
      linarith
    -- Since s ≤ s₀ + 1/L ≤ s₀ + B/L, g(r) + r*s ≤ g(kmax) + kmax*s!
    have hdec : g r + (r : ℝ) * s ≤ g kmax + (kmax : ℝ) * s := by
      have hconc_r := concave_right_slope hg (by omega) hstep_r kmax r (le_refl kmax) (by omega) hr_n
      have hcast_r : ((r - kmax : ℕ) : ℝ) = (r : ℝ) - (kmax : ℝ) := Nat.cast_sub (by omega)
      have hpos_r : (0 : ℝ) ≤ ((r - kmax : ℕ) : ℝ) := Nat.cast_nonneg _
      have hs_le : s ≤ s₀ + B / (L : ℝ) := by
        have h1B : 1 / (L : ℝ) ≤ B / (L : ℝ) := div_le_div_of_nonneg_right hB (le_of_lt hLposR)
        linarith
      have hmul : ((r - kmax : ℕ) : ℝ) * (-s₀ - B / (L : ℝ)) ≤
                  ((r - kmax : ℕ) : ℝ) * (-s) :=
        mul_le_mul_of_nonneg_left (by linarith) hpos_r
      rw [hcast_r] at hconc_r hmul
      linarith
    -- Now combine with Case 1 at kmax (which IS ≤ kmax!):
    have hbase_km := (mem_activeSet.mp hk).2 kmax (mem_activeSet.mp hkmax_mem).1
    have hdiff_km : (kmax : ℝ) - (k : ℝ) ≤ (L : ℝ) := by
      have : kmax ≤ k + L := by omega
      have hcast : (kmax : ℝ) ≤ (k : ℝ) + (L : ℝ) := by exact_mod_cast this
      linarith
    have hshift_km : ((kmax : ℝ) - (k : ℝ)) * (s - s₀) ≤ 1 := by
      calc ((kmax : ℝ) - (k : ℝ)) * (s - s₀)
          ≤ (L : ℝ) * (1 / (L : ℝ)) :=
            mul_le_mul hdiff_km hδ_hi hδ_lo (le_of_lt hLposR)
        _ = 1 := mul_one_div_cancel (ne_of_gt hLposR)
    linarith

/-- Pairwise counting identity on pairs `(k₁, k₂)` with `k₁ < k₂ ≤ n`:
the number of pairs inside `I` equals `L * (L - 1) / 2`. -/
lemma card_offDiag_pairs (I : Finset ℕ) :
    ((I ×ˢ I).filter (fun p => p.1 < p.2)).card * 2 = I.card * (I.card - 1) := by
  have h1 : (I.offDiag).card = I.card * (I.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have hsplit : I.offDiag =
      ((I ×ˢ I).filter (fun p => p.1 < p.2)) ∪
      ((I ×ˢ I).filter (fun p => p.2 < p.1)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_offDiag, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨ha, hb, hne⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨⟨ha, hb⟩, h⟩
      · exact Or.inr ⟨⟨ha, hb⟩, h⟩
    · rintro (⟨⟨ha, hb⟩, h⟩ | ⟨⟨ha, hb⟩, h⟩)
      · exact ⟨ha, hb, ne_of_lt h⟩
      · exact ⟨ha, hb, ne_of_gt h⟩
  have hdisj : Disjoint ((I ×ˢ I).filter (fun p => p.1 < p.2))
                        ((I ×ˢ I).filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_filter]
    intro p _ hlt hgt; omega
  have hswap : ((I ×ˢ I).filter (fun p => p.2 < p.1)).card =
      ((I ×ˢ I).filter (fun p => p.1 < p.2)).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
    · intro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_product] at h
      exact ⟨(b, a), by simp [Finset.mem_filter, Finset.mem_product, h.1.1, h.1.2, h.2], rfl⟩
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hswap] at h1
  omega

/-- For a discretely concave envelope, write `Lⱼ` for the number of
active indices at slope `sⱼ` and cutoff `B ≥ 1`. If every `Lⱼ ≥ 2` and
the intervals `[sⱼ, sⱼ + 1/Lⱼ]` are pairwise disjoint, the sum of the
counts is at most `8 (B + 1) ∑_{d=1}^n (n + 1 - d) / d`. -/
theorem universal_annular_shell_bound {n m : ℕ} {g : ℕ → ℝ} {B : ℝ}
    (hg : IsDiscreteConcave n g) (hB : 1 ≤ B)
    (s : Fin m → ℝ)
    (hL2 : ∀ j : Fin m, 2 ≤ activeCard n g B (s j))
    (hdisj : Pairwise fun j₁ j₂ =>
      Disjoint (Set.Icc (s j₁) (s j₁ + 1 / (activeCard n g B (s j₁) : ℝ)))
               (Set.Icc (s j₂) (s j₂ + 1 / (activeCard n g B (s j₂) : ℝ)))) :
    ∑ j : Fin m, (activeCard n g B (s j) : ℝ) ≤
      8 * (B + 1) * ∑ d ∈ Finset.Icc 1 n, (((n + 1 - d : ℕ) : ℝ) / (d : ℝ)) := by
  let J : Fin m → Set ℝ := fun j =>
    Set.Icc (s j) (s j + 1 / (activeCard n g B (s j) : ℝ))
  let P : Finset (ℕ × ℕ) :=
    ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter (fun p => p.1 < p.2)
  let E : ℕ × ℕ → Set ℝ := fun p =>
    {t : ℝ | p.1 ∈ activeSet n g (B + 1) t ∧ p.2 ∈ activeSet n g (B + 1) t}
  -- On each interval J j, every t ∈ J j has at least L_j*(L_j - 1)/2 active pairs in I_{B+1}(t)
  have hstep_j : ∀ j : Fin m,
      ENNReal.ofReal ((activeCard n g B (s j) : ℝ) / 4) ≤
        ∑ p ∈ P, volume (J j ∩ E p) := by
    intro j
    set Lj := activeCard n g B (s j)
    have hLj2 : 2 ≤ Lj := hL2 j
    have hLj_pos : (0 : ℝ) < (Lj : ℝ) := by exact_mod_cast (by omega : 0 < Lj)
    let Pj : Finset (ℕ × ℕ) :=
      ((activeSet n g B (s j)) ×ˢ (activeSet n g B (s j))).filter (fun p => p.1 < p.2)
    have hPj_sub : Pj ⊆ P := by
      intro p hp
      simp only [Pj, P, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨(mem_activeSet.mp hp.1.1).1, (mem_activeSet.mp hp.1.2).1⟩, hp.2⟩
    -- For every p ∈ Pj, J j ⊆ E p by activeSet_shift_subset!
    have hJj_sub : ∀ p ∈ Pj, J j ⊆ E p := by
      intro p hp t ht
      simp only [Pj, Finset.mem_filter, Finset.mem_product] at hp
      have hne : (activeSet n g B (s j)).Nonempty :=
        Finset.card_pos.mp (by omega : 0 < Lj)
      have hsub := activeSet_shift_subset hg hB hne ht.1 ht.2
      exact ⟨hsub hp.1.1, hsub hp.1.2⟩
    have hvol_Jj : volume (J j) = ENNReal.ofReal (1 / (Lj : ℝ)) := by
      simp only [J, Lj, Real.volume_Icc, add_sub_cancel_left]
    have hcard_Pj : (Lj : ℝ) ^ 2 / 4 ≤ (Pj.card : ℝ) := by
      have hc := card_offDiag_pairs (activeSet n g B (s j))
      change Pj.card * 2 = Lj * (Lj - 1) at hc
      have hnat : Lj ≤ 2 * (Lj - 1) := by omega
      have hmul : Lj * Lj ≤ 2 * (Lj * (Lj - 1)) := by nlinarith
      have h4 : Lj * Lj ≤ 4 * Pj.card := by omega
      have h4R : (Lj : ℝ) ^ 2 ≤ 4 * (Pj.card : ℝ) := by
        rw [sq]; exact_mod_cast h4
      linarith
    calc ENNReal.ofReal ((Lj : ℝ) / 4)
        = ENNReal.ofReal (((Lj : ℝ) ^ 2 / 4) * (1 / (Lj : ℝ))) := by
            congr 1; field_simp [ne_of_gt hLj_pos]
      _ ≤ ENNReal.ofReal ((Pj.card : ℝ) * (1 / (Lj : ℝ))) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard_Pj (by positivity))
      _ = (Pj.card : ENNReal) * ENNReal.ofReal (1 / (Lj : ℝ)) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = ∑ _p ∈ Pj, volume (J j) := by
            rw [Finset.sum_const, nsmul_eq_mul, hvol_Jj]
      _ = ∑ p ∈ Pj, volume (J j ∩ E p) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [Set.inter_eq_left.mpr (hJj_sub p hp)]
      _ ≤ ∑ p ∈ P, volume (J j ∩ E p) :=
            Finset.sum_le_sum_of_subset hPj_sub
  -- Sum over the disjoint shells and interchange the finite sums.
  have hsum_shells :
      ENNReal.ofReal ((∑ j : Fin m, (activeCard n g B (s j) : ℝ)) / 4) ≤
        ∑ p ∈ P, volume (E p) := by
    have hnonneg : ∀ j : Fin m, 0 ≤ (activeCard n g B (s j) : ℝ) / 4 := fun _ => by positivity
    calc ENNReal.ofReal ((∑ j : Fin m, (activeCard n g B (s j) : ℝ)) / 4)
        = ENNReal.ofReal (∑ j : Fin m, (activeCard n g B (s j) : ℝ) / 4) := by
            rw [Finset.sum_div]
      _ = ∑ j : Fin m, ENNReal.ofReal ((activeCard n g B (s j) : ℝ) / 4) :=
            ENNReal.ofReal_sum_of_nonneg fun j _ => hnonneg j
      _ ≤ ∑ j : Fin m, ∑ p ∈ P, volume (J j ∩ E p) :=
            Finset.sum_le_sum fun j _ => hstep_j j
      _ = ∑ p ∈ P, ∑ j : Fin m, volume (J j ∩ E p) := Finset.sum_comm
      _ ≤ ∑ p ∈ P, volume (E p) := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hdisj_p : Pairwise fun j₁ j₂ => Disjoint (J j₁ ∩ E p) (J j₂ ∩ E p) :=
              fun j₁ j₂ hne => (hdisj hne).mono Set.inter_subset_left Set.inter_subset_left
            have hmeas_j : ∀ j : Fin m, MeasurableSet (J j) := fun _ => measurableSet_Icc
            -- Use measure_biUnion_finset on J j intersected with E p via outer measure additivity:
            -- Since J j are disjoint measurable sets, ∑_j μ(J_j ∩ E_p) = μ((⋃_j J_j) ∩ E_p) ≤ μ(E_p)!
            have hadd : ∑ j : Fin m, volume (J j ∩ E p) =
                volume ((⋃ j : Fin m, J j) ∩ E p) := by
              have hres : ∀ j : Fin m, volume (J j ∩ E p) = (volume.restrict (E p)) (J j) := fun j =>
                (Measure.restrict_apply (hmeas_j j)).symm
              simp_rw [hres]
              have hbi := MeasureTheory.measure_biUnion_finset (μ := volume.restrict (E p))
                (s := (Finset.univ : Finset (Fin m))) (f := J)
                (fun j₁ _ j₂ _ hne => hdisj hne) (fun j _ => hmeas_j j)
              simp only [Finset.mem_univ, Set.iUnion_true] at hbi
              rw [← hbi, Measure.restrict_apply (MeasurableSet.iUnion hmeas_j)]
            rw [hadd]
            exact measure_mono Set.inter_subset_right
  -- Bound the total pair measure by 2(B+1) * ∑_{d=1}^n (n + 1 - d) / d.
  have hP_bound :
      ∑ p ∈ P, volume (E p) ≤
        ENNReal.ofReal (2 * (B + 1) * ∑ d ∈ Finset.Icc 1 n, (((n + 1 - d : ℕ) : ℝ) / (d : ℝ))) := by
    have hterm : ∀ p ∈ P, volume (E p) ≤ ENNReal.ofReal (2 * (B + 1) / ((p.2 - p.1 : ℕ) : ℝ)) := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      exact volume_pair_activeSet_le (by linarith) hp.2 (by omega)
    calc ∑ p ∈ P, volume (E p)
        ≤ ∑ p ∈ P, ENNReal.ofReal (2 * (B + 1) / ((p.2 - p.1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (∑ p ∈ P, 2 * (B + 1) / ((p.2 - p.1 : ℕ) : ℝ)) :=
            (ENNReal.ofReal_sum_of_nonneg fun p _ => by positivity).symm
      _ = ENNReal.ofReal (2 * (B + 1) * ∑ d ∈ Finset.Icc 1 n, (((n + 1 - d : ℕ) : ℝ) / (d : ℝ))) := by
            congr 1
            -- Group pairs p = (k₁, k₂) by difference d = k₂ - k₁ ∈ [1, n]
            have hgroup : ∑ p ∈ P, (1 / ((p.2 - p.1 : ℕ) : ℝ)) =
                ∑ d ∈ Finset.Icc 1 n, (((n + 1 - d : ℕ) : ℝ) / (d : ℝ)) := by
              rw [← Finset.sum_fiberwise_of_maps_to
                (g := fun p : ℕ × ℕ => p.2 - p.1) (t := Finset.Icc 1 n)]
              · refine Finset.sum_congr rfl fun d hd => ?_
                rw [Finset.mem_Icc] at hd
                have hconst : ∑ p ∈ P.filter (fun p => p.2 - p.1 = d),
                    (1 / ((p.2 - p.1 : ℕ) : ℝ)) =
                    ((P.filter (fun p => p.2 - p.1 = d)).card : ℝ) / (d : ℝ) := by
                  rw [Finset.sum_congr rfl fun p hp => by
                    rw [(Finset.mem_filter.mp hp).2]]
                  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
                rw [hconst]
                congr 1
                -- Count pairs (k₁, k₁ + d) with k₁ ≤ n - d: exactly n + 1 - d pairs!
                have hcard_d : (P.filter (fun p => p.2 - p.1 = d)).card = n + 1 - d := by
                  let f : ℕ → ℕ × ℕ := fun k => (k, k + d)
                  have heq_set : P.filter (fun p => p.2 - p.1 = d) =
                      (Finset.range (n + 1 - d)).image f := by
                    ext ⟨a, b⟩
                    simp only [P, f, Finset.mem_filter, Finset.mem_product,
                               Finset.mem_range, Finset.mem_image]
                    constructor
                    · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hsub⟩
                      exact ⟨a, by omega, Prod.ext rfl (by dsimp [f]; omega)⟩
                    · rintro ⟨k, hk, heq⟩
                      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
                  rw [heq_set, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
                      Finset.card_range]
                exact_mod_cast hcard_d
              · intro p hp
                simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
                rw [Finset.mem_Icc]; omega
            calc ∑ p ∈ P, 2 * (B + 1) / ((p.2 - p.1 : ℕ) : ℝ)
                = 2 * (B + 1) * ∑ p ∈ P, (1 / ((p.2 - p.1 : ℕ) : ℝ)) := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
              _ = 2 * (B + 1) * ∑ d ∈ Finset.Icc 1 n, (((n + 1 - d : ℕ) : ℝ) / (d : ℝ)) := by
                    rw [hgroup]
  -- Combine Steps 2 and 3 and multiply by 4!
  have hcomb := le_trans hsum_shells hP_bound
  have hrhs_nonneg : 0 ≤ 2 * (B + 1) * ∑ d ∈ Finset.Icc 1 n, (((n + 1 - d : ℕ) : ℝ) / (d : ℝ)) := by
    refine mul_nonneg (by linarith) (Finset.sum_nonneg fun d _ => by positivity)
  have hreal := (ENNReal.ofReal_le_ofReal_iff hrhs_nonneg).mp hcomb
  linarith

/-! ## Interpolation and coefficient error bounds -/

/-- Product polynomial in equation (1.1). The parameter `an` supplies
the leading coefficient and `r` lists the factors' roots. -/
noncomputable def prodPoly {n : ℕ} (an : ℂ) (r : Fin n → ℂ) : Polynomial ℂ :=
  Polynomial.C an * ∏ j : Fin n, (Polynomial.X - Polynomial.C (r j))

/-- Lagrange quotient polynomial `q_i(z) = a_n ∏_{j ≠ i} (z - r_j) = p̃(z) / (z - r_i)`. -/
noncomputable def lagrangeQ {n : ℕ} (an : ℂ) (r : Fin n → ℂ) (i : Fin n) : Polynomial ℂ :=
  Polynomial.C an * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (r j))

lemma prodPoly_eq_mul_lagrangeQ {n : ℕ} (an : ℂ) (r : Fin n → ℂ) (i : Fin n) :
    prodPoly an r = (Polynomial.X - Polynomial.C (r i)) * lagrangeQ an r i := by
  unfold prodPoly lagrangeQ
  rw [← Finset.mul_prod_erase Finset.univ (fun j => Polynomial.X - Polynomial.C (r j))
      (Finset.mem_univ i)]
  ring

/-- Exact derivative of `prodPoly` evaluated at `r i` equals `lagrangeQ an r i` evaluated at `r i`. -/
lemma derivative_prodPoly_eval {n : ℕ} (an : ℂ) (r : Fin n → ℂ) (i : Fin n) :
    (Polynomial.derivative (prodPoly an r)).eval (r i) = (lagrangeQ an r i).eval (r i) := by
  rw [prodPoly_eq_mul_lagrangeQ an r i, Polynomial.derivative_mul]
  simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub]

/-- Exact derivative of `lagrangeQ an r j` evaluated at `r i` for `j ≠ i`:
`q_j'(r_i) = p̃'(r_i) / (r_i - r_j)`. -/
lemma derivative_lagrangeQ_eval_ne {n : ℕ} (an : ℂ) (r : Fin n → ℂ)
    {i j : Fin n} (hij : i ≠ j) :
    (Polynomial.derivative (lagrangeQ an r j)).eval (r i) * (r i - r j) =
      (lagrangeQ an r i).eval (r i) := by
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have hfac : lagrangeQ an r j =
      (Polynomial.X - Polynomial.C (r i)) *
      (Polynomial.C an * ∏ k ∈ (Finset.univ.erase j).erase i, (Polynomial.X - Polynomial.C (r k))) := by
    unfold lagrangeQ
    rw [← Finset.mul_prod_erase (Finset.univ.erase j)
        (fun k => Polynomial.X - Polynomial.C (r k)) hi_mem]
    ring
  rw [hfac, Polynomial.derivative_mul]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
             sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
             Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
  -- Multiply by (r i - r j) to reconstruct lagrangeQ an r i evaluated at r i
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have herase : (Finset.univ.erase j).erase i = (Finset.univ.erase i).erase j :=
    Finset.erase_right_comm
  unfold lagrangeQ
  rw [← Finset.mul_prod_erase (Finset.univ.erase i)
      (fun k => Polynomial.X - Polynomial.C (r k)) hj_mem]
  rw [herase]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
             Polynomial.eval_X, Polynomial.eval_prod]
  ring

lemma derivative_finset_prod_linear {ι : Type*} (s : Finset ι) (r : ι → ℂ) :
    Polynomial.derivative (∏ j ∈ s, (Polynomial.X - Polynomial.C (r j))) =
      ∑ j ∈ s, ∏ k ∈ s.erase j, (Polynomial.X - Polynomial.C (r k)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
               sub_zero, one_mul, Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j ≠ a := fun h => ha (h ▸ hj)
    rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]

lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (x : ℂ) :
    (∑ j ∈ s, f j).eval x = ∑ j ∈ s, (f j).eval x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

/-- Exact derivative of `lagrangeQ an r i` evaluated at `r i`:
`q_i'(r_i) = q_i(r_i) * ∑_{j ≠ i} 1 / (r_i - r_j)`. -/
lemma derivative_lagrangeQ_eval_self {n : ℕ} (an : ℂ) (r : Fin n → ℂ)
    (hdist : Function.Injective r) (i : Fin n) :
    (Polynomial.derivative (lagrangeQ an r i)).eval (r i) =
      (lagrangeQ an r i).eval (r i) * ∑ j ∈ Finset.univ.erase i, (r i - r j)⁻¹ := by
  unfold lagrangeQ
  rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      derivative_finset_prod_linear]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, eval_finset_sum_poly,
             Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : r i - r j ≠ 0 := sub_ne_zero.mpr (fun heq => (Finset.mem_erase.mp hj).1 (hdist heq).symm)
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => r i - r k) hj]
  field_simp [hne]
  convert rfl

/-- For distinct nodes and a nonzero leading coefficient, assume the
displayed Lagrange expansion of `p - prodPoly an r`. If both denominators
are nonzero, the weight at node `i` equals the Aberth correction there
times `1 + ∑_{j ≠ i} w_j / (r_i - r_j)`. -/
theorem weierstrass_aberth_identity {n : ℕ} (an : ℂ) (r : Fin n → ℂ)
    (hdist : Function.Injective r) (han : an ≠ 0)
    (p : Polynomial ℂ) (w : Fin n → ℂ)
    (hlag : p - prodPoly an r = ∑ j : Fin n, Polynomial.C (w j) * lagrangeQ an r j)
    (i : Fin n)
    (hdp_ne : (Polynomial.derivative p).eval (r i) ≠ 0)
    (hden_ne : 1 - (p.eval (r i) / (Polynomial.derivative p).eval (r i)) *
        (∑ j ∈ Finset.univ.erase i, (r i - r j)⁻¹) ≠ 0) :
    let u := p.eval (r i) / (Polynomial.derivative p).eval (r i)
    let S := ∑ j ∈ Finset.univ.erase i, (r i - r j)⁻¹
    let A := u / (1 - u * S)
    w i = A * (1 + ∑ j ∈ Finset.univ.erase i, w j / (r i - r j)) := by
  intro u S A
  have hqi_ne : (lagrangeQ an r i).eval (r i) ≠ 0 := by
    unfold lagrangeQ
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
               Polynomial.eval_sub, Polynomial.eval_X]
    refine mul_ne_zero han (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
    exact sub_ne_zero.mpr (fun heq => (Finset.mem_erase.mp hj).1 (hdist heq).symm)
  -- Evaluate hlag at r i to get p(r_i) = w_i * q_i(r_i)
  have hpi : p.eval (r i) = w i * (lagrangeQ an r i).eval (r i) := by
    have hev := congr_arg (Polynomial.eval (r i)) hlag
    have hp0 : (prodPoly an r).eval (r i) = 0 := by
      rw [prodPoly_eq_mul_lagrangeQ an r i]; simp
    have hsum : (∑ j : Fin n, Polynomial.C (w j) * lagrangeQ an r j).eval (r i) =
        w i * (lagrangeQ an r i).eval (r i) := by
      rw [eval_finset_sum_poly, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp only [Polynomial.eval_mul, Polynomial.eval_C]
        have hq0 : (lagrangeQ an r j).eval (r i) = 0 := by
          unfold lagrangeQ
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
                     Polynomial.eval_sub, Polynomial.eval_X]
          have hi_in : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
          rw [Finset.prod_eq_zero hi_in (sub_self (r i)), mul_zero]
        rw [hq0, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [Polynomial.eval_sub, hp0, sub_zero] at hev
    rw [hev, hsum]
  -- Differentiate hlag and evaluate at r i
  have hderiv : (Polynomial.derivative p).eval (r i) =
      (lagrangeQ an r i).eval (r i) * (1 + w i * S + ∑ j ∈ Finset.univ.erase i, w j / (r i - r j)) := by
    have hd := congr_arg (fun f => (Polynomial.derivative f).eval (r i)) hlag
    simp only [Polynomial.derivative_sub, map_sum, Polynomial.derivative_mul,
               Polynomial.derivative_C, zero_mul, zero_add,
               Polynomial.eval_sub, eval_finset_sum_poly,
               Polynomial.eval_mul, Polynomial.eval_C] at hd
    rw [derivative_prodPoly_eval an r i] at hd
    have hsplit_sum :
        ∑ j : Fin n, w j * (Polynomial.derivative (lagrangeQ an r j)).eval (r i) =
        w i * ((lagrangeQ an r i).eval (r i) * S) +
        ∑ j ∈ Finset.univ.erase i, w j * ((lagrangeQ an r i).eval (r i) / (r i - r j)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · rw [derivative_lagrangeQ_eval_self an r hdist i]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hne : r i - r j ≠ 0 :=
          sub_ne_zero.mpr (fun heq => (Finset.mem_erase.mp hj).1 (hdist heq).symm)
        have hne_idx : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        have hdj := derivative_lagrangeQ_eval_ne an r hne_idx
        congr 1
        exact eq_div_of_mul_eq hne hdj
    rw [hsplit_sum] at hd
    have hpull : ∑ j ∈ Finset.univ.erase i, w j * ((lagrangeQ an r i).eval (r i) / (r i - r j)) =
        (lagrangeQ an r i).eval (r i) * ∑ j ∈ Finset.univ.erase i, w j / (r i - r j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpull] at hd
    linear_combination hd
  -- Solve for the weight at node i.
  have hwi_eq : w i * (1 - u * S) = u * (1 + ∑ j ∈ Finset.univ.erase i, w j / (r i - r j)) := by
    have hden2 : 1 + w i * S + ∑ j ∈ Finset.univ.erase i, w j / (r i - r j) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hderiv; exact hdp_ne hderiv
    dsimp only [u]
    rw [hpi, hderiv]
    field_simp [hdp_ne, hqi_ne, hden2]
    ring
  dsimp only [A]
  rw [div_mul_eq_mul_div]
  exact eq_div_of_mul_eq hden_ne (by linear_combination hwi_eq)

/-- If `Abar` is positive and each weighted row sum is at most `θ < 1`,
the assumed inequalities give `‖w i‖ ≤ Abar i / (1 - θ)` for every node. -/
theorem weierstrass_contraction_bound {n : ℕ} (hn : 0 < n)
    (w : Fin n → ℂ) (Abar : Fin n → ℝ) (r : Fin n → ℂ) (θ : ℝ)
    (hApos : ∀ i, 0 < Abar i)
    (hθ_lt : θ < 1)
    (hθ : ∀ i, ∑ j ∈ Finset.univ.erase i, Abar j / ‖r i - r j‖ ≤ θ)
    (hid : ∀ i, ‖w i‖ ≤ Abar i * (1 + ∑ j ∈ Finset.univ.erase i, ‖w j‖ / ‖r i - r j‖)) :
    ∀ i, ‖w i‖ ≤ Abar i / (1 - θ) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨imax, _, himax⟩ := Finset.exists_max_image Finset.univ (fun i => ‖w i‖ / Abar i) hne
  set W := ‖w imax‖ / Abar imax
  have hW_nonneg : 0 ≤ W := div_nonneg (norm_nonneg _) (le_of_lt (hApos imax))
  have hW_le : ∀ j, ‖w j‖ ≤ W * Abar j := fun j => by
    have h := himax j (Finset.mem_univ j)
    exact (div_le_iff₀ (hApos j)).mp h
  have hW_ineq : W ≤ 1 + θ * W := by
    have h1 := hid imax
    have h2 : ∑ j ∈ Finset.univ.erase imax, ‖w j‖ / ‖r imax - r j‖ ≤ W * θ := by
      calc ∑ j ∈ Finset.univ.erase imax, ‖w j‖ / ‖r imax - r j‖
          ≤ ∑ j ∈ Finset.univ.erase imax, (W * Abar j) / ‖r imax - r j‖ := by
              refine Finset.sum_le_sum fun j _ =>
                div_le_div_of_nonneg_right (hW_le j) (norm_nonneg _)
        _ = W * ∑ j ∈ Finset.univ.erase imax, Abar j / ‖r imax - r j‖ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ W * θ := mul_le_mul_of_nonneg_left (hθ imax) hW_nonneg
    have h3 : ‖w imax‖ ≤ Abar imax * (1 + W * θ) :=
      le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (hApos imax)))
    have h4 : W ≤ 1 + W * θ := (div_le_iff₀ (hApos imax)).mpr (by linarith)
    linarith
  have hW_bound : W ≤ 1 / (1 - θ) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  intro i
  calc ‖w i‖ ≤ W * Abar i := hW_le i
    _ ≤ (1 / (1 - θ)) * Abar i := mul_le_mul_of_nonneg_right hW_bound (le_of_lt (hApos i))
    _ = Abar i / (1 - θ) := by ring

/-- For `p = (X - z) q` and `deg q < n`, forward and backward synthetic
division bound each coefficient of `q` by `‖p‖₁ / max(1, ‖z‖)`. -/
theorem synthetic_div_coeff_bound {n : ℕ} (p q : Polynomial ℂ) (z : ℂ)
    (hp_eq : p = (Polynomial.X - Polynomial.C z) * q)
    (hq_deg : ∀ k ≥ n, q.coeff k = 0) :
    ∀ k < n, ‖q.coeff k‖ * max 1 ‖z‖ ≤ ∑ j ∈ Finset.range (n + 1), ‖p.coeff j‖ := by
  have hrec : ∀ j : ℕ, p.coeff j = (if j = 0 then 0 else q.coeff (j - 1)) - z * q.coeff j := by
    intro j
    cases j with
    | zero => simp [hp_eq, sub_mul]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [hp_eq, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
  -- Bound 1 (forward synthetic division, proves ‖q_k‖ ≤ ∑_{j=k+1}^n ‖p_j‖ when ‖z‖ ≤ 1,
  -- and more generally ‖q_k‖ * ‖z‖ ≤ ∑ ‖p_j‖ when ‖z‖ ≥ 1 via backward division!)
  intro k hk
  by_cases hz : ‖z‖ ≤ 1
  · rw [max_eq_left hz, mul_one]
    -- Backward induction from n down to k: q_m = p_{m+1} + z * q_{m+1},
    -- so ‖q_m‖ ≤ ∑_{j=m+1}^n ‖p_j‖!
    suffices h : ∀ d : ℕ, ∀ m : ℕ, m + d = n → ‖q.coeff m‖ ≤ ∑ j ∈ Finset.Icc (m + 1) n, ‖p.coeff j‖ by
      calc ‖q.coeff k‖ ≤ ∑ j ∈ Finset.Icc (k + 1) n, ‖p.coeff j‖ :=
            h (n - k) k (by omega)
        _ ≤ ∑ j ∈ Finset.range (n + 1), ‖p.coeff j‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
              (fun _ _ _ => norm_nonneg _)
    intro d
    induction d with
    | zero =>
      intro m hm
      have h0 : q.coeff m = 0 := hq_deg m (by omega)
      rw [h0, norm_zero]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    | succ d ih =>
      intro m hm
      have hnext := ih (m + 1) (by omega)
      have hrel := hrec (m + 1)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hrel
      have hqm : q.coeff m = p.coeff (m + 1) + z * q.coeff (m + 1) := by linear_combination -hrel
      have hsplit : Finset.Icc (m + 1) n = insert (m + 1) (Finset.Icc (m + 2) n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotin : m + 1 ∉ Finset.Icc (m + 2) n := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnotin]
      calc ‖q.coeff m‖ = ‖p.coeff (m + 1) + z * q.coeff (m + 1)‖ := by rw [hqm]
        _ ≤ ‖p.coeff (m + 1)‖ + ‖z‖ * ‖q.coeff (m + 1)‖ := by
            simpa [norm_mul] using norm_add_le (p.coeff (m + 1)) (z * q.coeff (m + 1))
        _ ≤ ‖p.coeff (m + 1)‖ + 1 * ‖q.coeff (m + 1)‖ := by
            nlinarith [norm_nonneg (q.coeff (m + 1))]
        _ ≤ ‖p.coeff (m + 1)‖ + ∑ j ∈ Finset.Icc (m + 2) n, ‖p.coeff j‖ := by
            linarith
  · push Not at hz
    rw [max_eq_right (le_of_lt hz)]
    -- Forward induction from 0 up to k: z * q_m = q_{m-1} - p_m,
    -- so ‖z‖ * ‖q_m‖ ≤ ∑_{j=0}^m ‖p_j‖ (since ‖z‖ > 1)!
    suffices h : ∀ m < n, ‖q.coeff m‖ * ‖z‖ ≤ ∑ j ∈ Finset.range (m + 1), ‖p.coeff j‖ by
      calc ‖q.coeff k‖ * ‖z‖ ≤ ∑ j ∈ Finset.range (k + 1), ‖p.coeff j‖ := h k hk
        _ ≤ ∑ j ∈ Finset.range (n + 1), ‖p.coeff j‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              (fun _ _ _ => norm_nonneg _)
    intro m hm
    induction m with
    | zero =>
      have h0 := hrec 0
      simp only [↓reduceIte, zero_sub] at h0
      have : z * q.coeff 0 = -p.coeff 0 := by linear_combination h0
      rw [Finset.sum_range_one]
      have hnorm : ‖z * q.coeff 0‖ = ‖p.coeff 0‖ := by rw [this, norm_neg]
      rw [norm_mul, mul_comm] at hnorm
      exact le_of_eq hnorm
    | succ m ih =>
      have hprev := ih (by omega)
      have hrel := hrec (m + 1)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hrel
      have hzm : z * q.coeff (m + 1) = q.coeff m - p.coeff (m + 1) := by linear_combination hrel
      rw [Finset.sum_range_succ]
      have hqm_le : ‖q.coeff m‖ ≤ ‖q.coeff m‖ * ‖z‖ := by
        nlinarith [norm_nonneg (q.coeff m)]
      calc ‖q.coeff (m + 1)‖ * ‖z‖ = ‖z * q.coeff (m + 1)‖ := by rw [norm_mul, mul_comm]
        _ = ‖q.coeff m - p.coeff (m + 1)‖ := by rw [hzm]
        _ ≤ ‖q.coeff m‖ + ‖p.coeff (m + 1)‖ := norm_sub_le _ _
        _ ≤ (∑ j ∈ Finset.range (m + 1), ‖p.coeff j‖) + ‖p.coeff (m + 1)‖ := by linarith

/-- Discrete Parseval identity for the unnormalized Fourier transform
on the `N`th roots of unity. -/
lemma dft_parseval_fin {N : ℕ} (hN : 0 < N) (c : Fin N → ℂ) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
    ∑ r : Fin N, ‖∑ k : Fin N, c k * (ω ^ r.val) ^ k.val‖ ^ 2 =
      (N : ℝ) * ∑ k : Fin N, ‖c k‖ ^ 2 := by
  intro ω
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]
    have harg : (2 * Real.pi * Complex.I / (N : ℂ)) = ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hω_powN : ω ^ N = 1 := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
    have heq : (N : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hN0]
    rw [heq, Complex.exp_two_pi_mul_I]
  -- Orthogonality: for 0 < d < N, ω^d ≠ 1 so ∑_{r=0}^{N-1} (ω^d)^r = 0!
  have hω_ne1 : ∀ d : ℕ, 0 < d → d < N → ω ^ d ≠ 1 := by
    intro d hd0 hdN h1
    dsimp only [ω] at h1
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨m, hm⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
    have hdm : (d : ℂ) = (m : ℂ) * (N : ℂ) := by
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI
      have h' : (d : ℂ) / (N : ℂ) * (2 * Real.pi * Complex.I) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        linear_combination hm
      have hdiv : (d : ℂ) / (N : ℂ) = (m : ℂ) := mul_right_cancel₀ h2piI h'
      exact (div_eq_iff hN0).mp hdiv
    have hdmZ : (d : ℤ) = m * (N : ℤ) := by exact_mod_cast hdm
    have h1' : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd0
    have h2' : (d : ℤ) < (N : ℤ) := by exact_mod_cast hdN
    have hNposZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
    rcases le_or_gt m 0 with hm0 | hm1
    · nlinarith
    · have : (1 : ℤ) ≤ m := by omega
      nlinarith
  -- Expand ‖∑ c_k ω^{rk}‖² = ∑_{k, l} c_k conj(c_l) ω^{r(k - l)} in ℂ and cast!
  have hC : ((∑ r : Fin N, ‖∑ k : Fin N, c k * (ω ^ r.val) ^ k.val‖ ^ 2 : ℝ) : ℂ) =
      ((N : ℝ) * ∑ k : Fin N, ‖c k‖ ^ 2 : ℝ) := by
    push_cast
    have hexp : ∀ r : Fin N,
        (‖∑ k : Fin N, c k * (ω ^ r.val) ^ k.val‖ : ℂ) ^ 2 =
        ∑ k : Fin N, ∑ l : Fin N,
          c k * starRingEnd ℂ (c l) * ((ω ^ r.val) ^ k.val * starRingEnd ℂ ((ω ^ r.val) ^ l.val)) := by
      intro r
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [map_mul]; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : ∀ k : Fin N,
        ∑ r : Fin N, ∑ l : Fin N,
          c k * starRingEnd ℂ (c l) * ((ω ^ r.val) ^ k.val * starRingEnd ℂ ((ω ^ r.val) ^ l.val)) =
        ∑ l : Fin N, c k * starRingEnd ℂ (c l) *
          ∑ r : Fin N, ((ω ^ r.val) ^ k.val * starRingEnd ℂ ((ω ^ r.val) ^ l.val)) := by
      intro k
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hswap]
    have horth : ∀ k l : Fin N,
        ∑ r : Fin N, ((ω ^ r.val) ^ k.val * starRingEnd ℂ ((ω ^ r.val) ^ l.val)) =
          if k = l then (N : ℂ) else 0 := by
      intro k l
      have hconj : ∀ z : ℂ, ‖z‖ = 1 → starRingEnd ℂ z = z⁻¹ := fun z hz => by
        have h1 : z * starRingEnd ℂ z = 1 := by
          rw [Complex.mul_conj, ← Complex.sq_norm, hz]; norm_num
        exact eq_inv_of_mul_eq_one_right h1
      have hωr_norm : ∀ r : ℕ, ‖ω ^ r‖ = 1 := fun r => by rw [norm_pow, hω_norm, one_pow]
      by_cases hkl : k = l
      · subst hkl
        simp only [↓reduceIte]
        have h1 : ∀ r : Fin N, (ω ^ r.val) ^ k.val * starRingEnd ℂ ((ω ^ r.val) ^ k.val) = 1 := by
          intro r
          rw [Complex.mul_conj, ← Complex.sq_norm, norm_pow, hωr_norm, one_pow]; norm_num
        rw [Finset.sum_congr rfl fun r _ => h1 r]
        simp
      · simp only [hkl, ↓reduceIte]
        -- Let ζ = ω^k / ω^l (which is a nontrivial N-th root of unity!)
        let ζ : ℂ := ω ^ k.val * (ω ^ l.val)⁻¹
        have hterm : ∀ r : Fin N,
            (ω ^ r.val) ^ k.val * starRingEnd ℂ ((ω ^ r.val) ^ l.val) = ζ ^ r.val := by
          intro r
          rw [hconj _ (by rw [norm_pow, hωr_norm, one_pow])]
          dsimp only [ζ]
          rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
              mul_comm r.val k.val, mul_comm r.val l.val]
        simp_rw [hterm]
        have hζN : ζ ^ N = 1 := by
          dsimp only [ζ]
          rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm k.val N, mul_comm l.val N,
              pow_mul, pow_mul, hω_powN, one_pow, one_pow, inv_one, mul_one]
        have hζ_ne1 : ζ ≠ 1 := by
          intro h1
          have hkl_eq : ω ^ k.val = ω ^ l.val := by
            have hne0 : ω ^ l.val ≠ 0 := pow_ne_zero _ (by intro h0; rw [h0, norm_zero] at hω_norm; norm_num at hω_norm)
            exact (mul_inv_eq_one₀ hne0).mp h1
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkl) with hlt | hgt
          · have hd : ω ^ (l.val - k.val) = 1 := by
              have hne0 : ω ^ k.val ≠ 0 := pow_ne_zero _ (by intro h0; rw [h0, norm_zero] at hω_norm; norm_num at hω_norm)
              have hadd : ω ^ k.val * ω ^ (l.val - k.val) = ω ^ k.val * 1 := by
                rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), mul_one, hkl_eq]
              exact mul_left_cancel₀ hne0 hadd
            exact hω_ne1 (l.val - k.val) (by omega) (by omega) hd
          · have hd : ω ^ (k.val - l.val) = 1 := by
              have hne0 : ω ^ l.val ≠ 0 := pow_ne_zero _ (by intro h0; rw [h0, norm_zero] at hω_norm; norm_num at hω_norm)
              have hadd : ω ^ l.val * ω ^ (k.val - l.val) = ω ^ l.val * 1 := by
                rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), mul_one, ← hkl_eq]
              exact mul_left_cancel₀ hne0 hadd
            exact hω_ne1 (k.val - l.val) (by omega) (by omega) hd
        -- Geometric sum ∑_{r=0}^{N-1} ζ^r = (ζ^N - 1)/(ζ - 1) = 0
        have hgeom : (ζ - 1) * ∑ r : Fin N, ζ ^ r.val = 0 := by
          rw [Fin.sum_univ_eq_sum_range (fun r => ζ ^ r), mul_comm, geom_sum_mul, hζN, sub_self]
        exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne1)
    simp_rw [horth]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.mul_conj, ← Complex.sq_norm]; push_cast; ring
  exact_mod_cast hC

/-- For `p = (X - z) q`, the squared coefficient norms satisfy
`|1 - ‖z‖|² ‖q‖₂² ≤ ‖p‖₂²`. The estimate is useful off the unit circle. -/
theorem parseval_dft_q_norm_bound {n : ℕ} (p q : Polynomial ℂ) (z : ℂ)
    (hp_eq : p = (Polynomial.X - Polynomial.C z) * q)
    (hp_deg : ∀ k ≥ n + 1, p.coeff k = 0)
    (hq_deg : ∀ k ≥ n + 1, q.coeff k = 0) :
    |1 - ‖z‖| ^ 2 * ∑ k : Fin (n + 1), ‖q.coeff k.val‖ ^ 2 ≤
      ∑ k : Fin (n + 1), ‖p.coeff k.val‖ ^ 2 := by
  let N := n + 1
  have hN : 0 < N := Nat.succ_pos n
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]
    have harg : (2 * Real.pi * Complex.I / (N : ℂ)) = ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have heval_p : ∀ r : Fin N,
      ∑ k : Fin N, p.coeff k.val * (ω ^ r.val) ^ k.val = p.eval (ω ^ r.val) := by
    intro r
    rw [Polynomial.eval_eq_sum_range' (n := N)]
    · exact Fin.sum_univ_eq_sum_range (fun k => p.coeff k * (ω ^ r.val) ^ k) N
    · by_contra hge
      push Not at hge
      have hlead := hp_deg p.natDegree (by omega)
      have hne : p ≠ 0 := by
        intro hp0; subst hp0; simp at hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hne hlead
  have heval_q : ∀ r : Fin N,
      ∑ k : Fin N, q.coeff k.val * (ω ^ r.val) ^ k.val = q.eval (ω ^ r.val) := by
    intro r
    rw [Polynomial.eval_eq_sum_range' (n := N)]
    · exact Fin.sum_univ_eq_sum_range (fun k => q.coeff k * (ω ^ r.val) ^ k) N
    · by_contra hge
      push Not at hge
      have hlead := hq_deg q.natDegree (by omega)
      have hne : q ≠ 0 := by
        intro hq0; subst hq0; simp at hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hne hlead
  have hPp := dft_parseval_fin hN (fun k : Fin N => p.coeff k.val)
  have hPq := dft_parseval_fin hN (fun k : Fin N => q.coeff k.val)
  have hpt : ∀ r : Fin N,
      |1 - ‖z‖| ^ 2 * ‖q.eval (ω ^ r.val)‖ ^ 2 ≤ ‖p.eval (ω ^ r.val)‖ ^ 2 := by
    intro r
    have hev : p.eval (ω ^ r.val) = (ω ^ r.val - z) * q.eval (ω ^ r.val) := by
      rw [hp_eq]; simp
    have hdist : |1 - ‖z‖| ≤ ‖ω ^ r.val - z‖ := by
      have h1 : ‖ω ^ r.val‖ = 1 := by rw [norm_pow, hω_norm, one_pow]
      rw [← h1]
      exact abs_norm_sub_norm_le (ω ^ r.val) z
    rw [hev, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by rwa [abs_of_nonneg (abs_nonneg _), abs_of_nonneg (norm_nonneg _)])) (sq_nonneg _)
  have hsum_le :
      |1 - ‖z‖| ^ 2 * ∑ r : Fin N, ‖q.eval (ω ^ r.val)‖ ^ 2 ≤
        ∑ r : Fin N, ‖p.eval (ω ^ r.val)‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => hpt r
  have hPp' : ∑ r : Fin N, ‖p.eval (ω ^ r.val)‖ ^ 2 = (N : ℝ) * ∑ k : Fin N, ‖p.coeff k.val‖ ^ 2 := by
    simp_rw [← heval_p]; exact hPp
  have hPq' : ∑ r : Fin N, ‖q.eval (ω ^ r.val)‖ ^ 2 = (N : ℝ) * ∑ k : Fin N, ‖q.coeff k.val‖ ^ 2 := by
    simp_rw [← heval_q]; exact hPq
  rw [hPp', hPq'] at hsum_le
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  nlinarith

/-- Solve the scalar inequality `err ≤ S₁ ‖ã‖₁ + S₂ ‖ã‖₂` using
the two assumed triangle bounds. The denominator stays positive when
`S₁ sqrtn1 + S₂ < 1`. -/
theorem lagrange_aberth_certificate_l1_l2
    (err norm2_a norm1_a norm2_at norm1_at S₁ S₂ sqrtn1 : ℝ)
    (hS₁ : 0 ≤ S₁) (hS₂ : 0 ≤ S₂)
    (htri2 : norm2_at ≤ norm2_a + err)
    (htri1 : norm1_at ≤ norm1_a + sqrtn1 * err)
    (hlag : err ≤ S₁ * norm1_at + S₂ * norm2_at)
    (halpha : S₁ * sqrtn1 + S₂ < 1) :
    err ≤ (S₁ * norm1_a + S₂ * norm2_a) / (1 - (S₁ * sqrtn1 + S₂)) := by
  have h1 : err ≤ S₁ * (norm1_a + sqrtn1 * err) + S₂ * (norm2_a + err) := by
    have ha := mul_le_mul_of_nonneg_left htri1 hS₁
    have hb := mul_le_mul_of_nonneg_left htri2 hS₂
    linarith
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- With `S₁ = 0` and `S₂ = Bbar < 1`, the relative coefficient
error is at most `Bbar / (1 - Bbar)` for positive input norm. -/
theorem lagrange_aberth_certificate
    (err norm2_a norm2_at Bbar : ℝ)
    (hnorm_pos : 0 < norm2_a) (hB0 : 0 ≤ Bbar) (hB1 : Bbar < 1)
    (htri : norm2_at ≤ norm2_a + err)
    (hlag : err ≤ Bbar * norm2_at) :
    err / norm2_a ≤ Bbar / (1 - Bbar) := by
  have h := lagrange_aberth_certificate_l1_l2 err norm2_a 0 norm2_at 0 0 Bbar 0
    (le_refl 0) hB0 htri (by simp) (by simpa using hlag) (by simpa using hB1)
  simp only [zero_mul, zero_add] at h
  rw [div_le_iff₀ hnorm_pos]
  calc err ≤ Bbar * norm2_a / (1 - Bbar) := h
    _ = Bbar / (1 - Bbar) * norm2_a := by ring

/-! ## Sensitivity of the Ehrlich–Aberth correction -/

/-- Perturb the Aberth sum from `a` to `a_tilde`, keeping the Newton
step `N` fixed. The identity and its norm form require both denominators
to be nonzero. Bini gives the corresponding difference of updated
iterates in Section 2.1 of [his 2024 article](https://doi.org/10.1553/etna_vol61s1).
Here the difference is taken between the corrections, reversing the sign. -/
theorem bini_ea_fmm_perturbation (N a a_tilde : ℂ)
    (h1 : 1 - N * a ≠ 0) (h2 : 1 - N * a_tilde ≠ 0) :
    N / (1 - N * a) - N / (1 - N * a_tilde) =
      N ^ 2 / ((1 - N * a_tilde) * (1 - N * a)) * (a - a_tilde) ∧
    ‖N / (1 - N * a) - N / (1 - N * a_tilde)‖ =
      ‖N‖ ^ 2 / (‖1 - N * a_tilde‖ * ‖1 - N * a‖) * ‖a - a_tilde‖ := by
  have hid : N / (1 - N * a) - N / (1 - N * a_tilde) =
      N ^ 2 / ((1 - N * a_tilde) * (1 - N * a)) * (a - a_tilde) := by
    rw [div_sub_div _ _ h1 h2, div_mul_eq_mul_div]
    congr 1
    · ring
    · ring
  refine ⟨hid, ?_⟩
  rw [hid, norm_mul, norm_div, norm_pow, norm_mul]

/-! ## Area bound for a sweep with separate step and cutoff parameters -/

/-- Convex slope monotonicity: if `f : ℝ → ℝ` is convex on `ℝ`, `a < b ≤ c < d`,
and `f a ≤ f b`, then `f c ≤ f d`. -/
lemma convex_mono_right {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {a b c d : ℝ} (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (hle : f a ≤ f b) : f c ≤ f d := by
  -- Express b as a convex combination of a and c (if b < c), or use b = c directly,
  -- then express c as a convex combination of b and d!
  have hbc_le : f b ≤ f c := by
    rcases eq_or_lt_of_le hbc with rfl | hlt
    · exact le_refl _
    · have hden : 0 < c - a := by linarith
      set t : ℝ := (b - a) / (c - a)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hden)
      have ht1 : 0 ≤ 1 - t := by
        rw [sub_nonneg, div_le_one hden]; linarith
      have hconv : t * c + (1 - t) * a = b := by
        dsimp only [t]; field_simp [ne_of_gt hden]; ring
      have hineq := hf.2 (Set.mem_univ c) (Set.mem_univ a) ht0 ht1 (by ring)
      simp only [smul_eq_mul] at hineq
      rw [hconv] at hineq
      have ht_pos : 0 < t := div_pos (by linarith) hden
      nlinarith
  have hden2 : 0 < d - a := by linarith
  set u : ℝ := (c - a) / (d - a)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (le_of_lt hden2)
  have hu1 : 0 ≤ 1 - u := by
    rw [sub_nonneg, div_le_one hden2]; linarith
  have hconv2 : u * d + (1 - u) * a = c := by
    dsimp only [u]; field_simp [ne_of_gt hden2]; ring
  have hineq2 := hf.2 (Set.mem_univ d) (Set.mem_univ a) hu0 hu1 (by ring)
  simp only [smul_eq_mul] at hineq2
  rw [hconv2] at hineq2
  have hu_pos : 0 < u := div_pos (by linarith) hden2
  nlinarith

/-- Telescoping bound along any strictly increasing grid `s : ℕ → ℝ` for a convex function `f`:
for any subset `I ⊆ range m` of indices where `f (s j) ≤ f (s (j + 1))` and `lo ≤ f (s j)`, `f (s (j+1)) ≤ hi`,
the sum of increments `∑_{j ∈ I} (f (s (j+1)) - f (s j)) ≤ hi - lo`! -/
lemma convex_increasing_sum_le {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (s : ℕ → ℝ) (hs : StrictMono s) (lo hi : ℝ) (hlo_hi : lo ≤ hi)
    (m : ℕ) (I : Finset ℕ) (hI_sub : I ⊆ Finset.range m)
    (hI_inc : ∀ j ∈ I, f (s j) ≤ f (s (j + 1)))
    (hI_lo : ∀ j ∈ I, lo ≤ f (s j))
    (hI_hi : ∀ j ∈ I, f (s (j + 1)) ≤ hi) :
    ∑ j ∈ I, (f (s (j + 1)) - f (s j)) ≤ hi - lo := by
  -- Prove by induction on k ≤ m that if I_k := I.filter (· < k) is nonempty with max jmax < k,
  -- then ∑_{j ∈ I_k} (f(s(j+1)) - f(s j)) ≤ f(s k) - lo!
  suffices hmain : ∀ k : ℕ, k ≤ m →
      (I.filter (· < k)).Nonempty →
      ∑ j ∈ I.filter (· < k), (f (s (j + 1)) - f (s j)) ≤ f (s k) - lo by
    by_cases hne : I.Nonempty
    · let jmax := I.max' hne
      have hjmax_mem : jmax ∈ I := Finset.max'_mem I hne
      have hjmax_lt : jmax < m := Finset.mem_range.mp (hI_sub hjmax_mem)
      have heq : I.filter (· < jmax + 1) = I := by
        ext j
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hj
        have hle := Finset.le_max' I j hj
        omega
      have hne' : (I.filter (· < jmax + 1)).Nonempty := by rw [heq]; exact hne
      have hbd := hmain (jmax + 1) (by omega) hne'
      rw [heq] at hbd
      linarith [hI_hi jmax hjmax_mem]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      linarith
  intro k hk hne
  induction k with
  | zero =>
    exfalso
    rcases hne with ⟨j, hj⟩
    simp at hj
  | succ k ih =>
    have hsplit : I.filter (· < k + 1) =
        if k ∈ I then insert k (I.filter (· < k)) else I.filter (· < k) := by
      ext j
      by_cases hkI : k ∈ I
      · simp only [hkI, ↓reduceIte, Finset.mem_filter, Finset.mem_insert]
        constructor
        · intro ⟨hjI, hlt⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
          · exact Or.inr ⟨hjI, h⟩
          · exact Or.inl h
        · rintro (h | ⟨hjI, hlt⟩)
          · subst h; exact ⟨hkI, Nat.lt_succ_self _⟩
          · exact ⟨hjI, Nat.lt_succ_of_lt hlt⟩
      · simp only [hkI, ↓reduceIte, Finset.mem_filter]
        constructor
        · intro ⟨hjI, hlt⟩
          refine ⟨hjI, ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
          · exact h
          · subst h; exact absurd hjI hkI
        · intro ⟨hjI, hlt⟩
          exact ⟨hjI, Nat.lt_succ_of_lt hlt⟩
    rw [hsplit]
    by_cases hkI : k ∈ I
    · simp only [hkI, ↓reduceIte]
      have hk_notin : k ∉ I.filter (· < k) := by simp
      rw [Finset.sum_insert hk_notin]
      by_cases hne_prev : (I.filter (· < k)).Nonempty
      · have hprev := ih (by omega) hne_prev
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne_prev, Finset.sum_empty]
        linarith [hI_lo k hkI]
    · simp only [hkI, ↓reduceIte]
      have hne_prev : (I.filter (· < k)).Nonempty := by
        rw [hsplit] at hne; simpa [hkI] using hne
      have hprev := ih (by omega) hne_prev
      obtain ⟨j₀, hj₀⟩ := hne_prev
      rw [Finset.mem_filter] at hj₀
      have hmono : f (s k) ≤ f (s (k + 1)) :=
        convex_mono_right hf (hs (Nat.lt_succ_self j₀)) (hs.monotone (by omega))
          (hs (Nat.lt_succ_self k)) (hI_inc j₀ hj₀.1)
      linarith

/-- Symmetric telescoping bound for decreasing steps of a convex function `f`:
`∑_{j ∈ I} (f (s j) - f (s (j+1))) ≤ hi - lo`! Proved cleanly by reflecting `t ↦ f (-t)`. -/
lemma convex_decreasing_sum_le {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (s : ℕ → ℝ) (hs : StrictMono s) (lo hi : ℝ) (hlo_hi : lo ≤ hi)
    (m : ℕ) (I : Finset ℕ) (hI_sub : I ⊆ Finset.range m)
    (hI_dec : ∀ j ∈ I, f (s (j + 1)) ≤ f (s j))
    (hI_lo : ∀ j ∈ I, lo ≤ f (s (j + 1)))
    (hI_hi : ∀ j ∈ I, f (s j) ≤ hi) :
    ∑ j ∈ I, (f (s j) - f (s (j + 1))) ≤ hi - lo := by
  let f' : ℝ → ℝ := fun t => f (-t)
  have hf' : ConvexOn ℝ Set.univ f' := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    dsimp only [f']
    have hneg : -(a • x + b • y) = a • (-x) + b • (-y) := by
      simp only [smul_eq_mul]; ring
    rw [hneg]
    exact hf.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
  -- Reflect sequence s'(r) = -s(m - r) for r ≤ m, and linearly extend above m to keep StrictMono
  let s' : ℕ → ℝ := fun r =>
    if r ≤ m then -s (m - r) else -s 0 + ((r - m : ℕ) : ℝ)
  have hs' : StrictMono s' := by
    intro a b hab
    dsimp only [s']
    by_cases ha : a ≤ m
    · by_cases hb : b ≤ m
      · simp only [ha, hb, ↓reduceIte, neg_lt_neg_iff]
        exact hs (by omega)
      · simp only [ha, hb, ↓reduceIte]
        have hle : s 0 ≤ s (m - a) := hs.monotone (Nat.zero_le _)
        have hpos : (0 : ℝ) < ((b - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - m)
        linarith
    · have hb : ¬ b ≤ m := by omega
      simp only [ha, hb, ↓reduceIte]
      have hlt : ((a - m : ℕ) : ℝ) < ((b - m : ℕ) : ℝ) := by exact_mod_cast (by omega : a - m < b - m)
      linarith
  let I' : Finset ℕ := I.image (fun j => m - 1 - j)
  have hI'_sub : I' ⊆ Finset.range m := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
    have hjm := Finset.mem_range.mp (hI_sub hj)
    exact Finset.mem_range.mpr (by omega)
  have hbij : ∑ r ∈ I', (f' (s' (r + 1)) - f' (s' r)) =
      ∑ j ∈ I, (f (s j) - f (s (j + 1))) := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjm := Finset.mem_range.mp (hI_sub hj)
      have h1 : m - 1 - j + 1 ≤ m := by omega
      have h2 : m - 1 - j ≤ m := by omega
      have e1 : m - (m - 1 - j + 1) = j := by omega
      have e2 : m - (m - 1 - j) = j + 1 := by omega
      simp only [f', s', h1, h2, ↓reduceIte, e1, e2, neg_neg]
    · intro a ha b hb heq
      dsimp only at heq
      have ham := Finset.mem_range.mp (hI_sub ha)
      have hbm := Finset.mem_range.mp (hI_sub hb)
      omega
  rw [← hbij]
  refine convex_increasing_sum_le hf' s' hs' lo hi hlo_hi m I' hI'_sub ?_ ?_ ?_
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
    have hjm := Finset.mem_range.mp (hI_sub hj)
    have h1 : m - 1 - j + 1 ≤ m := by omega
    have h2 : m - 1 - j ≤ m := by omega
    have e1 : m - (m - 1 - j + 1) = j := by omega
    have e2 : m - (m - 1 - j) = j + 1 := by omega
    simp only [f', s', h1, h2, ↓reduceIte, e1, e2, neg_neg]
    exact hI_dec j hj
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
    have hjm := Finset.mem_range.mp (hI_sub hj)
    have h2 : m - 1 - j ≤ m := by omega
    have e2 : m - (m - 1 - j) = j + 1 := by omega
    simp only [f', s', h2, ↓reduceIte, e2, neg_neg]
    exact hI_lo j hj
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
    have hjm := Finset.mem_range.mp (hI_sub hj)
    have h1 : m - 1 - j + 1 ≤ m := by omega
    have e1 : m - (m - 1 - j + 1) = j := by omega
    simp only [f', s', h1, ↓reduceIte, e1, neg_neg]
    exact hI_hi j hj

/-- Supporting tangent function `ℓ_s(x) = M(s) - s * x` is convex in `s` for any fixed `x`,
where `M(s) = max_{0 ≤ k ≤ n} (g k + k * s)`. -/
noncomputable def maxEnv (n : ℕ) (g : ℕ → ℝ) (s : ℝ) : ℝ :=
  (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
    (fun k => g k + (k : ℝ) * s)

lemma convexOn_tangent_line (n : ℕ) (g : ℕ → ℝ) (x : ℝ) :
    ConvexOn ℝ Set.univ (fun s => maxEnv n g s - s * x) := by
  refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab => ?_⟩
  dsimp only
  rw [sub_le_iff_le_add]
  unfold maxEnv
  refine Finset.sup'_le _ _ fun k hk => ?_
  have h1 : g k + (k : ℝ) * s₁ ≤ maxEnv n g s₁ := Finset.le_sup' (fun r => g r + (r : ℝ) * s₁) hk
  have h2 : g k + (k : ℝ) * s₂ ≤ maxEnv n g s₂ := Finset.le_sup' (fun r => g r + (r : ℝ) * s₂) hk
  change g k + (k : ℝ) * (a * s₁ + b * s₂) ≤
    a * (maxEnv n g s₁ - s₁ * x) + b * (maxEnv n g s₂ - s₂ * x) + (a * s₁ + b * s₂) * x
  have heq : g k + (k : ℝ) * (a * s₁ + b * s₂) - (a * s₁ + b * s₂) * x =
      a * (g k + (k : ℝ) * s₁ - s₁ * x) + b * (g k + (k : ℝ) * s₂ - s₂ * x) := by
    have : (a + b) * g k = g k := by rw [hab, one_mul]
    linarith
  have hm1 : a * (g k + (k : ℝ) * s₁ - s₁ * x) ≤ a * (maxEnv n g s₁ - s₁ * x) :=
    mul_le_mul_of_nonneg_left (by linarith) ha
  have hm2 : b * (g k + (k : ℝ) * s₂ - s₂ * x) ≤ b * (maxEnv n g s₂ - s₂ * x) :=
    mul_le_mul_of_nonneg_left (by linarith) hb
  linarith

/-- Elementary integral `∫_{a}^{b} x dx = (b² - a²) / 2` via FTC (`d/dx (x²) = 2x`). -/
private lemma integral_x_eq (a b : ℝ) :
    ∫ x in a..b, x = (b ^ 2 - a ^ 2) / 2 := by
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    intro x _
    have h := hasDerivAt_pow 2 x
    convert h using 1; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul continuous_id).intervalIntegrable a b)
  rw [intervalIntegral.integral_const_mul] at hftc
  linarith

/-- Elementary triangle integral: `∫_{a}^{b} (b - x) dx = (b - a)² / 2`. -/
private lemma integral_left_wedge (a b c : ℝ) :
    ∫ x in a..b, (b - x) * c = (b - a) ^ 2 / 2 * c := by
  have h1 : IntervalIntegrable (fun _ : ℝ => b) volume a b := continuous_const.intervalIntegrable a b
  have h2 : IntervalIntegrable (fun x : ℝ => x) volume a b := continuous_id.intervalIntegrable a b
  rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const, integral_x_eq, smul_eq_mul]
  ring

/-- Elementary triangle integral: `∫_{a}^{b} (x - a) dx = (b - a)² / 2`. -/
private lemma integral_right_wedge (a b c : ℝ) :
    ∫ x in a..b, (x - a) * c = (b - a) ^ 2 / 2 * c := by
  have h1 : IntervalIntegrable (fun x : ℝ => x) volume a b := continuous_id.intervalIntegrable a b
  have h2 : IntervalIntegrable (fun _ : ℝ => a) volume a b := continuous_const.intervalIntegrable a b
  rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub h1 h2,
      integral_x_eq, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Given a strictly increasing sequence of slopes, write `δⱼ = uⱼ - lⱼ`.
Assume `δⱼ ≥ 1`, step `τ / (δⱼ + 1)`, and the stated intersection and strip
bounds. Then `∑ δⱼ ≤ 16 (B + τ) n / τ` and `∑ (δⱼ + 1) ≤ 32 (B + τ) n / τ`.
For `τ = B` the second bound gives `64 n` for these nontrivial slices.
For comparison, Imbach and Moroz count all slices in Lemma 2.1(ii)
of [their preprint](https://arxiv.org/abs/2302.06244). -/
theorem decoupled_area_packing_shell_bound {n m : ℕ}
    (g : ℕ → ℝ) (g_cont : ℝ → ℝ) (B τ : ℝ) (hB : 0 < B) (hτ : 0 < τ)
    (s : ℕ → ℝ) (hs : StrictMono s)
    (l u : Fin m → ℝ)
    (hl0 : ∀ j, 0 ≤ l j) (hun : ∀ j, u j ≤ (n : ℝ))
    (hδ1 : ∀ j, 1 ≤ u j - l j)
    (hstep : ∀ j : Fin m, s (j.val + 1) - s j.val = τ / (u j - l j + 1))
    (hp_lo : ∀ j : Fin m, l j ≤ (maxEnv n g (s (j.val + 1)) - maxEnv n g (s j.val)) / (s (j.val + 1) - s j.val))
    (hp_hi : ∀ j : Fin m, (maxEnv n g (s (j.val + 1)) - maxEnv n g (s j.val)) / (s (j.val + 1) - s j.val) ≤ u j)
    (hstrip_lo : ∀ j : Fin m, ∀ x ∈ Set.Icc (l j) (u j),
      g_cont x ≤ maxEnv n g (s j.val) - s j.val * x ∧
      g_cont x ≤ maxEnv n g (s (j.val + 1)) - s (j.val + 1) * x)
    (hstrip_hi : ∀ j : Fin m, ∀ x ∈ Set.Icc (l j) (u j),
      maxEnv n g (s j.val) - s j.val * x ≤ g_cont x + B + τ ∧
      maxEnv n g (s (j.val + 1)) - s (j.val + 1) * x ≤ g_cont x + B + τ) :
    (∑ j : Fin m, (u j - l j)) ≤ (16 * (B + τ) / τ) * (n : ℝ) ∧
    (∑ j : Fin m, (u j - l j + 1)) ≤ (32 * (B + τ) / τ) * (n : ℝ) := by
  let p : Fin m → ℝ := fun j =>
    (maxEnv n g (s (j.val + 1)) - maxEnv n g (s j.val)) / (s (j.val + 1) - s j.val)
  let Δs : Fin m → ℝ := fun j => s (j.val + 1) - s j.val
  have hΔs_pos : ∀ j : Fin m, 0 < Δs j := fun j => sub_pos.mpr (hs (Nat.lt_succ_self j.val))
  -- Exact identity: ℓ_{s(j+1)}(x) - ℓ_{s(j)}(x) = (p j - x) * Δs j!
  have hdiff_eq : ∀ (j : Fin m) (x : ℝ),
      (maxEnv n g (s (j.val + 1)) - s (j.val + 1) * x) -
      (maxEnv n g (s j.val) - s j.val * x) = (p j - x) * Δs j := by
    intro j x
    dsimp only [p, Δs]
    have hne : s (j.val + 1) - s j.val ≠ 0 := ne_of_gt (hΔs_pos j)
    field_simp [hne]
    ring
  -- Define left and right wedge height functions on [0, n]
  let wL : Fin m → ℝ → ℝ := fun j x =>
    Set.indicator (Set.Icc (l j) (p j)) (fun x => (p j - x) * Δs j) x
  let wR : Fin m → ℝ → ℝ := fun j x =>
    Set.indicator (Set.Icc (p j) (u j)) (fun x => (x - p j) * Δs j) x
  -- At every x ∈ [0, n], ∑ j, (wL j x + wR j x) ≤ 2 * (B + τ).
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) (n : ℝ),
      (∑ j : Fin m, (wL j x + wR j x)) ≤ 2 * (B + τ) := by
    intro x _
    rw [Finset.sum_add_distrib]
    let f : ℝ → ℝ := fun t => maxEnv n g t - t * x
    have hf : ConvexOn ℝ Set.univ f := convexOn_tangent_line n g x
    -- Bound ∑ j, wL j x ≤ B + τ using convex_increasing_sum_le
    have hL_bd : ∑ j : Fin m, wL j x ≤ B + τ := by
      let I_L : Finset ℕ := (Finset.univ.filter (fun j : Fin m => x ∈ Set.Icc (l j) (p j))).image Fin.val
      have hI_sub : I_L ⊆ Finset.range m := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
        exact Finset.mem_range.mpr j.isLt
      have hsum_eq : ∑ j : Fin m, wL j x = ∑ k ∈ I_L, (f (s (k + 1)) - f (s k)) := by
        rw [Finset.sum_image (fun a _ b _ h => Fin.ext h)]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m => x ∈ Set.Icc (l j) (p j))]
        have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin m => x ∉ Set.Icc (l j) (p j)), wL j x = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_filter] at hj
          exact Set.indicator_of_notMem hj.2 _
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_filter] at hj
        dsimp only [wL, f]
        rw [Set.indicator_of_mem hj.2, hdiff_eq j x]
      rw [hsum_eq]
      have hbd := convex_increasing_sum_le hf s hs (g_cont x) (g_cont x + B + τ) (by linarith) m I_L hI_sub
        (by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
          rw [Finset.mem_filter] at hj
          have hsub := hdiff_eq j x
          have hnn : 0 ≤ (p j - x) * Δs j := mul_nonneg (by linarith [hj.2.2]) (le_of_lt (hΔs_pos j))
          dsimp only [f]; linarith)
        (by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
          rw [Finset.mem_filter] at hj
          have hx_lu : x ∈ Set.Icc (l j) (u j) := ⟨hj.2.1, le_trans hj.2.2 (hp_hi j)⟩
          exact (hstrip_lo j x hx_lu).1)
        (by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
          rw [Finset.mem_filter] at hj
          have hx_lu : x ∈ Set.Icc (l j) (u j) := ⟨hj.2.1, le_trans hj.2.2 (hp_hi j)⟩
          exact (hstrip_hi j x hx_lu).2)
      linarith
    -- Bound ∑ j, wR j x ≤ B + τ using convex_decreasing_sum_le
    have hR_bd : ∑ j : Fin m, wR j x ≤ B + τ := by
      let I_R : Finset ℕ := (Finset.univ.filter (fun j : Fin m => x ∈ Set.Icc (p j) (u j))).image Fin.val
      have hI_sub : I_R ⊆ Finset.range m := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
        exact Finset.mem_range.mpr j.isLt
      have hsum_eq : ∑ j : Fin m, wR j x = ∑ k ∈ I_R, (f (s k) - f (s (k + 1))) := by
        rw [Finset.sum_image (fun a _ b _ h => Fin.ext h)]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m => x ∈ Set.Icc (p j) (u j))]
        have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin m => x ∉ Set.Icc (p j) (u j)), wR j x = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_filter] at hj
          exact Set.indicator_of_notMem hj.2 _
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_filter] at hj
        dsimp only [wR, f]
        rw [Set.indicator_of_mem hj.2]
        have hsub := hdiff_eq j x
        linarith
      rw [hsum_eq]
      have hbd := convex_decreasing_sum_le hf s hs (g_cont x) (g_cont x + B + τ) (by linarith) m I_R hI_sub
        (by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
          rw [Finset.mem_filter] at hj
          have hsub := hdiff_eq j x
          have hnp : (p j - x) * Δs j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith [hj.2.1]) (le_of_lt (hΔs_pos j))
          dsimp only [f]; linarith)
        (by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
          rw [Finset.mem_filter] at hj
          have hx_lu : x ∈ Set.Icc (l j) (u j) := ⟨le_trans (hp_lo j) hj.2.1, hj.2.2⟩
          exact (hstrip_lo j x hx_lu).2)
        (by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
          rw [Finset.mem_filter] at hj
          have hx_lu : x ∈ Set.Icc (l j) (u j) := ⟨le_trans (hp_lo j) hj.2.1, hj.2.2⟩
          exact (hstrip_hi j x hx_lu).1)
      linarith
    linarith
  -- Integrate both sides over Set.Ioc 0 n.
  have h0n : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hint_L : ∀ j : Fin m,
      IntegrableOn (wL j) (Set.Ioc (0 : ℝ) (n : ℝ)) volume ∧
      ∫ x in Set.Ioc (0 : ℝ) (n : ℝ), wL j x = (p j - l j) ^ 2 / 2 * Δs j := by
    intro j
    have hlp : l j ≤ p j := hp_lo j
    have hpn : p j ≤ (n : ℝ) := le_trans (hp_hi j) (hun j)
    have hcont : Continuous (fun x => (p j - x) * Δs j) := by continuity
    have hint : IntegrableOn (wL j) (Set.Ioc (0 : ℝ) (n : ℝ)) volume :=
      (hcont.integrableOn_Ioc).indicator measurableSet_Icc
    refine ⟨hint, ?_⟩
    rw [MeasureTheory.integral_indicator measurableSet_Icc,
        MeasureTheory.Measure.restrict_restrict measurableSet_Icc]
    have hinter : Set.Icc (l j) (p j) ∩ Set.Ioc (0 : ℝ) (n : ℝ) =ᵐ[volume] Set.Ioc (l j) (p j) := by
      have h1 : Set.Ioc (l j) (p j) ⊆ Set.Icc (l j) (p j) ∩ Set.Ioc (0 : ℝ) (n : ℝ) := by
        intro x ⟨hx1, hx2⟩
        exact ⟨⟨le_of_lt hx1, hx2⟩, ⟨lt_of_le_of_lt (hl0 j) hx1, le_trans hx2 hpn⟩⟩
      exact MeasureTheory.ae_eq_set.mpr ⟨by
        have hsub : (Set.Icc (l j) (p j) ∩ Set.Ioc (0 : ℝ) (n : ℝ)) \ Set.Ioc (l j) (p j) ⊆ {l j} := by
          intro x ⟨⟨⟨hx1, hx2⟩, _⟩, hxnot⟩
          rw [Set.mem_Ioc] at hxnot
          simp only [Set.mem_singleton_iff]
          by_contra hne
          have hlt : l j < x := lt_of_le_of_ne hx1 (Ne.symm hne)
          exact hxnot ⟨hlt, hx2⟩
        exact measure_mono_null hsub (measure_singleton _),
        by rw [Set.sdiff_eq_empty.mpr h1]; simp⟩
    rw [MeasureTheory.setIntegral_congr_set hinter, ← intervalIntegral.integral_of_le hlp]
    exact integral_left_wedge (l j) (p j) (Δs j)
  have hint_R : ∀ j : Fin m,
      IntegrableOn (wR j) (Set.Ioc (0 : ℝ) (n : ℝ)) volume ∧
      ∫ x in Set.Ioc (0 : ℝ) (n : ℝ), wR j x = (u j - p j) ^ 2 / 2 * Δs j := by
    intro j
    have hpu : p j ≤ u j := hp_hi j
    have hp0 : 0 ≤ p j := le_trans (hl0 j) (hp_lo j)
    have hcont : Continuous (fun x => (x - p j) * Δs j) := by continuity
    have hint : IntegrableOn (wR j) (Set.Ioc (0 : ℝ) (n : ℝ)) volume :=
      (hcont.integrableOn_Ioc).indicator measurableSet_Icc
    refine ⟨hint, ?_⟩
    rw [MeasureTheory.integral_indicator measurableSet_Icc,
        MeasureTheory.Measure.restrict_restrict measurableSet_Icc]
    have hinter : Set.Icc (p j) (u j) ∩ Set.Ioc (0 : ℝ) (n : ℝ) =ᵐ[volume] Set.Ioc (p j) (u j) := by
      have h1 : Set.Ioc (p j) (u j) ⊆ Set.Icc (p j) (u j) ∩ Set.Ioc (0 : ℝ) (n : ℝ) := by
        intro x ⟨hx1, hx2⟩
        exact ⟨⟨le_of_lt hx1, hx2⟩, ⟨lt_of_le_of_lt hp0 hx1, le_trans hx2 (hun j)⟩⟩
      exact MeasureTheory.ae_eq_set.mpr ⟨by
        have hsub : (Set.Icc (p j) (u j) ∩ Set.Ioc (0 : ℝ) (n : ℝ)) \ Set.Ioc (p j) (u j) ⊆ {p j} := by
          intro x ⟨⟨⟨hx1, hx2⟩, _⟩, hxnot⟩
          rw [Set.mem_Ioc] at hxnot
          simp only [Set.mem_singleton_iff]
          by_contra hne
          have hlt : p j < x := lt_of_le_of_ne hx1 (Ne.symm hne)
          exact hxnot ⟨hlt, hx2⟩
        exact measure_mono_null hsub (measure_singleton _),
        by rw [Set.sdiff_eq_empty.mpr h1]; simp⟩
    rw [MeasureTheory.setIntegral_congr_set hinter, ← intervalIntegral.integral_of_le hpu]
    exact integral_right_wedge (p j) (u j) (Δs j)
  -- Sum of integrals ≤ ∫_{Ioc 0 n} 2*(B+τ) = 2*(B+τ)*n
  have harea :
      ∑ j : Fin m, (((p j - l j) ^ 2 / 2 + (u j - p j) ^ 2 / 2) * Δs j) ≤ 2 * (B + τ) * (n : ℝ) := by
    have hsum_both : ∀ S : Finset (Fin m),
        IntegrableOn (fun x => ∑ j ∈ S, (wL j x + wR j x)) (Set.Ioc (0 : ℝ) (n : ℝ)) volume ∧
        ∑ j ∈ S, ∫ x in Set.Ioc (0 : ℝ) (n : ℝ), (wL j x + wR j x) =
          ∫ x in Set.Ioc (0 : ℝ) (n : ℝ), ∑ j ∈ S, (wL j x + wR j x) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        refine ⟨integrableOn_zero, ?_⟩
        simp
      | @insert a S ha ih =>
        have ha_int : IntegrableOn (fun x => wL a x + wR a x) (Set.Ioc (0 : ℝ) (n : ℝ)) volume :=
          (hint_L a).1.add (hint_R a).1
        have hfun : (fun x => ∑ j ∈ insert a S, (wL j x + wR j x)) =
            (fun x => (wL a x + wR a x) + ∑ j ∈ S, (wL j x + wR j x)) := by
          ext x; exact Finset.sum_insert ha
        rw [hfun, Finset.sum_insert ha]
        refine ⟨ha_int.add ih.1, ?_⟩
        rw [MeasureTheory.integral_add ha_int ih.1, ih.2]
    have hlhs :
        ∑ j : Fin m, (((p j - l j) ^ 2 / 2 + (u j - p j) ^ 2 / 2) * Δs j) =
          ∑ j : Fin m, ∫ x in Set.Ioc (0 : ℝ) (n : ℝ), (wL j x + wR j x) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MeasureTheory.integral_add (hint_L j).1 (hint_R j).1, (hint_L j).2, (hint_R j).2]
      ring
    have hrhs : ∫ _x in Set.Ioc (0 : ℝ) (n : ℝ), (2 * (B + τ)) = 2 * (B + τ) * (n : ℝ) := by
      rw [← intervalIntegral.integral_of_le h0n, intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hlhs, (hsum_both Finset.univ).2, ← hrhs]
    refine MeasureTheory.setIntegral_mono_on (hsum_both Finset.univ).1
      (continuous_const.integrableOn_Ioc) measurableSet_Ioc
      (fun x hx => hpt x ⟨le_of_lt hx.1, hx.2⟩)
  -- Each term satisfies ((p-l)^2/2 + (u-p)^2/2)*Δs ≥ (τ/8) * (u - l).
  have hlower :
      (τ / 8) * (∑ j : Fin m, (u j - l j)) ≤
        ∑ j : Fin m, (((p j - l j) ^ 2 / 2 + (u j - p j) ^ 2 / 2) * Δs j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    set δ := u j - l j
    have hδ : 1 ≤ δ := hδ1 j
    have hsq : δ ^ 2 / 4 ≤ (p j - l j) ^ 2 / 2 + (u j - p j) ^ 2 / 2 := by
      have hsum_pl : (p j - l j) + (u j - p j) = δ := by dsimp only [δ]; ring
      nlinarith [sq_nonneg ((p j - l j) - (u j - p j))]
    have hstep_lb : τ / (2 * δ) ≤ Δs j := by
      dsimp only [Δs]; rw [hstep j]
      exact div_le_div_of_nonneg_left (le_of_lt hτ) (by linarith) (by linarith)
    calc (τ / 8) * δ
        = (δ ^ 2 / 4) * (τ / (2 * δ)) := by field_simp [show δ ≠ 0 by linarith]; ring
      _ ≤ ((p j - l j) ^ 2 / 2 + (u j - p j) ^ 2 / 2) * Δs j :=
          mul_le_mul hsq hstep_lb (by positivity) (by positivity)
  have h1 : (∑ j : Fin m, (u j - l j)) ≤ (16 * (B + τ) / τ) * (n : ℝ) := by
    have hcomb : (τ / 8) * (∑ j : Fin m, (u j - l j)) ≤ 2 * (B + τ) * (n : ℝ) :=
      le_trans hlower harea
    have : (∑ j : Fin m, (u j - l j)) ≤ (2 * (B + τ) * (n : ℝ)) / (τ / 8) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    calc ∑ j : Fin m, (u j - l j) ≤ (2 * (B + τ) * (n : ℝ)) / (τ / 8) := this
      _ = (16 * (B + τ) / τ) * (n : ℝ) := by field_simp [ne_of_gt hτ]; ring
  have h2 : (∑ j : Fin m, (u j - l j + 1)) ≤ (32 * (B + τ) / τ) * (n : ℝ) := by
    have hle2 : ∑ j : Fin m, (u j - l j + 1) ≤ 2 * ∑ j : Fin m, (u j - l j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      linarith [hδ1 j]
    calc ∑ j : Fin m, (u j - l j + 1)
        ≤ 2 * ∑ j : Fin m, (u j - l j) := hle2
      _ ≤ 2 * ((16 * (B + τ) / τ) * (n : ℝ)) := by linarith
      _ = (32 * (B + τ) / τ) * (n : ℝ) := by ring
  exact ⟨h1, h2⟩

end CertifiedRoots.FastStage2
