import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Tropical splitting, scaling and companion matrices

These auxiliary results concern a split of a log-envelope at a vertex.
For Proposition 3.1 on scaling and normalization, see `AllRoots/Heights.lean`
and `AllRoots/Normalization.lean`. Theorem 3.2 in `AllRoots/Disks.lean`
converts relative root displacements to coefficient error bounds.

* `tropical_coupling_decay`, `parabolic_bilinear_decay` and
  `concave_coupling_max_at_vertex` control the cross terms of a split.
* `continuous_scaling_single_edge_zero` treats an affine envelope.
  `trop_companion_similarity` gives the diagonal similarity for scaled
  coefficients.
* `stage1_split_inductive_step` bounds one perturbed product coefficient.
  `stage1_tree_bound` propagates a given error recurrence through a binary tree.
-/

namespace CertifiedRoots.TropicalStage1

open Real Complex BigOperators Finset Matrix

/-- A discrete function `g : ℕ → ℝ` is concave on `[0, n]` if its forward
differences `g(k+1) - g(k)` are non-increasing for `k + 1 < n`. -/
def IsDiscreteConcave (n : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ k, k + 2 ≤ n → g (k + 2) - g (k + 1) ≤ g (k + 1) - g k

/-- Discrete concavity implies that differences `g(b) - g(a)` are monotone
non-increasing under right-translation: `g(a + h + 1) - g(a + 1) ≤ g(a + h) - g(a)`. -/
lemma concave_diff_shift {n : ℕ} {g : ℕ → ℝ} (hg : IsDiscreteConcave n g) :
    ∀ a b c : ℕ, a ≤ b → b + c ≤ n →
      g (b + c) - g b ≤ g (a + c) - g a := by
  intro a b c hab hbc
  induction c with
  | zero => simp
  | succ c ih =>
    have hprev := ih (by omega)
    -- Need: g (b + c + 1) - g (b + c) ≤ g (a + c + 1) - g (a + c)
    have hstep : ∀ x y : ℕ, x ≤ y → y + 1 ≤ n → g (y + 1) - g y ≤ g (x + 1) - g x := by
      intro x y hxy hyn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hxy
      induction k with
      | zero => simp
      | succ k ihk =>
        have h1 := ihk (by omega) (by omega)
        have h2 := hg (x + k) (by omega)
        have heq1 : x + (k + 1) + 1 = (x + k) + 2 := by omega
        have heq2 : x + (k + 1) = (x + k) + 1 := by omega
        rw [heq1, heq2]
        linarith
    have h1 := hstep (a + c) (b + c) (by omega) (by omega)
    have e1 : b + (c + 1) = (b + c) + 1 := by omega
    have e2 : a + (c + 1) = (a + c) + 1 := by omega
    rw [e1, e2]
    linarith

/-- Discrete concavity slope bound to the left of vertex `d`:
if the left step at `d` satisfies `g d - g (d - 1) ≥ sL`, then for all `a ≤ b ≤ d`,
`g b - g a ≥ (b - a) * sL`. -/
lemma concave_left_slope {n d : ℕ} {g : ℕ → ℝ} {sL : ℝ}
    (hg : IsDiscreteConcave n g) (hdn : d ≤ n) (hd1 : 1 ≤ d)
    (hsL : sL ≤ g d - g (d - 1)) :
    ∀ a b : ℕ, a ≤ b → b ≤ d → ((b - a : ℕ) : ℝ) * sL ≤ g b - g a := by
  intro a b hab hbd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (by omega) (by omega)
    have hstep : g d - g (d - 1) ≤ g (a + k + 1) - g (a + k) := by
      have h := concave_diff_shift hg (a + k) (d - 1) 1 (by omega) (by omega)
      have e1 : d - 1 + 1 = d := by omega
      rw [e1] at h
      exact h
    have e2 : a + (k + 1) = (a + k) + 1 := by omega
    rw [e2, Nat.cast_add, Nat.cast_one]
    linarith

/-- Discrete concavity slope bound to the right of vertex `d`:
if the right step at `d` satisfies `g (d + 1) - g d ≤ sR`, then for all `d ≤ a ≤ b ≤ n`,
`g b - g a ≤ (b - a) * sR`. -/
lemma concave_right_slope {n d : ℕ} {g : ℕ → ℝ} {sR : ℝ}
    (hg : IsDiscreteConcave n g) (_hd1 : d + 1 ≤ n)
    (hsR : g (d + 1) - g d ≤ sR) :
    ∀ a b : ℕ, d ≤ a → a ≤ b → b ≤ n → g b - g a ≤ ((b - a : ℕ) : ℝ) * sR := by
  intro a b hda hab hbn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (by omega) (by omega)
    have hstep : g (a + k + 1) - g (a + k) ≤ g (d + 1) - g d := by
      exact concave_diff_shift hg d (a + k) 1 (by omega) (by omega)
    have e2 : a + (k + 1) = (a + k) + 1 := by omega
    rw [e2, Nat.cast_add, Nat.cast_one]
    linarith

/-- Dimensionless tropical cross-coupling weight `Γ(s, t) = exp(g(s) + g(d+t) - g(d) - g(s+t))`. -/
noncomputable def Gamma (g : ℕ → ℝ) (d s t : ℕ) : ℝ :=
  Real.exp (g s + g (d + t) - g d - g (s + t))

/-- The coupling is one along either edge. For `s < d` and
`0 < t ≤ n - d`, a strict slope gap bounds the coupling by
`exp(sR - sL) ^ min(d - s, t)`. -/
theorem tropical_coupling_decay {n d : ℕ} {g : ℕ → ℝ} {sL sR : ℝ}
    (hg : IsDiscreteConcave n g) (hd1 : 1 ≤ d) (hdn : d + 1 ≤ n)
    (hsL : sL ≤ g d - g (d - 1)) (hsR : g (d + 1) - g d ≤ sR) (hgap : sR < sL) :
    (∀ t, Gamma g d d t = 1) ∧
    (∀ s, Gamma g d s 0 = 1) ∧
    (∀ s t, s < d → 0 < t → t ≤ n - d →
      0 < Gamma g d s t ∧
      Gamma g d s t ≤ (Real.exp (sR - sL)) ^ (min (d - s) t) ∧
      (Real.exp (sR - sL)) ^ (min (d - s) t) ≤ Real.exp (sR - sL) ∧
      Real.exp (sR - sL) < 1) := by
  refine ⟨fun t => by simp [Gamma], fun s => by simp [Gamma], ?_⟩
  intro s t hsd ht0 htm
  have hpos : 0 < Gamma g d s t := Real.exp_pos _
  have hgam_lt1 : Real.exp (sR - sL) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgam_pos : 0 < Real.exp (sR - sL) := Real.exp_pos _
  have hmin1 : 1 ≤ min (d - s) t := le_min (by omega) (by omega)
  have hpow_le : (Real.exp (sR - sL)) ^ (min (d - s) t) ≤ Real.exp (sR - sL) := by
    calc (Real.exp (sR - sL)) ^ (min (d - s) t)
        ≤ (Real.exp (sR - sL)) ^ 1 :=
          pow_le_pow_of_le_one (le_of_lt hgam_pos) (le_of_lt hgam_lt1) hmin1
      _ = Real.exp (sR - sL) := pow_one _
  have hexp_le : g s + g (d + t) - g d - g (s + t) ≤
      ((min (d - s) t : ℕ) : ℝ) * (sR - sL) := by
    by_cases hcase : s + t ≤ d
    · have hmin : min (d - s) t = t := min_eq_right (by omega)
      rw [hmin]
      have hL := concave_left_slope hg (by omega) hd1 hsL s (s + t) (by omega) hcase
      have hR := concave_right_slope hg hdn hsR d (d + t) (le_refl d) (by omega) (by omega)
      rw [Nat.add_sub_cancel_left] at hL hR
      linarith
    · have hmin : min (d - s) t = d - s := min_eq_left (by omega)
      rw [hmin]
      have hL := concave_left_slope hg (by omega) hd1 hsL s d (by omega) (le_refl d)
      have hR := concave_right_slope hg hdn hsR (s + t) (d + t) (by omega) (by omega) (by omega)
      have hsub : d + t - (s + t) = d - s := by omega
      rw [hsub] at hR
      linarith
  have hgam_pow : Gamma g d s t ≤ (Real.exp (sR - sL)) ^ (min (d - s) t) := by
    unfold Gamma
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr hexp_le
  exact ⟨hpos, hgam_pow, hpow_le, hgam_lt1⟩

/-- For `g(k) = -(α/2) k² + β k + c` and `s ≤ d`, the coupling
equals `exp(-α (d - s) t)`. -/
theorem parabolic_bilinear_decay (α β c : ℝ) (d s t : ℕ) (hsd : s ≤ d) :
    let g : ℕ → ℝ := fun k => -(α / 2) * (k : ℝ) ^ 2 + β * (k : ℝ) + c
    Gamma g d s t = Real.exp (-α * ((d - s : ℕ) : ℝ) * (t : ℝ)) := by
  intro g
  unfold Gamma
  congr 1
  simp only [g, Nat.cast_add, Nat.cast_sub hsd]
  ring

/-- **Exact concave bandwidth maximality**:
For any discrete concave envelope `g` and any cross term `(s, t)` with `s < d`, `t > 0`,
and `Δ = min(d - s, t)`, the coupling exponent is maximized at the symmetric vertex pair
`(d - Δ, Δ)`: `g(s) + g(d + t) - g(d) - g(s + t) ≤ g(d - Δ) + g(d + Δ) - 2 g(d)`. -/
theorem concave_coupling_max_at_vertex {n d s t : ℕ} {g : ℕ → ℝ}
    (hg : IsDiscreteConcave n g) (hdn : d ≤ n) (hsd : s ≤ d) (htm : t ≤ n - d) :
    let Δ := min (d - s) t
    g s + g (d + t) - g d - g (s + t) ≤ g (d - Δ) + g (d + Δ) - 2 * g d := by
  intro Δ
  by_cases hcase : s + t ≤ d
  · have hΔ : Δ = t := min_eq_right (by omega)
    rw [hΔ]
    have h1 := concave_diff_shift hg s (d - t) t (by omega) (by omega)
    have e1 : d - t + t = d := by omega
    rw [e1] at h1
    linarith
  · have hΔ : Δ = d - s := min_eq_left (by omega)
    rw [hΔ]
    have e1 : d - (d - s) = s := by omega
    rw [e1]
    have h1 := concave_diff_shift hg d (s + t) (d - s) (by omega) (by omega)
    have e2 : s + t + (d - s) = d + t := by omega
    rw [e2] at h1
    linarith

/-! ## Optimal Continuous Scaling and Tropically-Balanced Hessenberg Matrix -/

/-- Dynamic-range objective `Φ(s) = max_{0≤k≤n} (g(k) + k s) - min(g(0), g(n) + n s)`. -/
noncomputable def Phi (n : ℕ) (g : ℕ → ℝ) (s : ℝ) : ℝ :=
  (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
    (fun k => g k + (k : ℝ) * s) - min (g 0) (g n + (n : ℝ) * s)

/-- For an affine log-envelope, the shift by the negative slope
makes every scaled ordinate equal and gives `Phi = 0`. -/
theorem continuous_scaling_single_edge_zero (n : ℕ) (_hn : 0 < n) (g₀ slope : ℝ) :
    let g : ℕ → ℝ := fun k => g₀ + (k : ℝ) * slope
    Phi n g (-slope) = 0 := by
  intro g
  unfold Phi
  have hconst : ∀ k ∈ Finset.range (n + 1), g k + (k : ℝ) * (-slope) = g₀ := by
    intro k _
    dsimp only [g]; ring
  have hsup : (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
      (fun k => g k + (k : ℝ) * (-slope)) = g₀ := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun k hk => le_of_eq (hconst k hk)
    · exact le_trans (le_of_eq (hconst 0 (Finset.mem_range.mpr (Nat.succ_pos n))).symm)
        (Finset.le_sup' (f := fun k => g k + (k : ℝ) * (-slope))
          (Finset.mem_range.mpr (Nat.succ_pos n)))
  have hend : g n + (n : ℝ) * (-slope) = g₀ := by dsimp only [g]; ring
  have h0 : g 0 = g₀ := by dsimp only [g]; ring
  rw [hsup, hend, h0, min_self, sub_self]

/-- Frobenius companion matrix for the input coefficients `a`.
The identity in `trop_companion_similarity` relates it to the scaled
matrix `tropCompanion` by a diagonal change of basis. -/
noncomputable def frobeniusCompanion {n : ℕ} (a : Fin (n + 1) → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if j.val = n - 1 then -(a ⟨i.val, by omega⟩ / a ⟨n, by omega⟩)
    else if i.val = j.val + 1 then 1
    else 0

noncomputable def tropCompanion {n : ℕ} (atilde : Fin (n + 1) → ℂ) (e : Fin (n + 1) → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if j.val = n - 1 then
      -(atilde ⟨i.val, by omega⟩ / atilde ⟨n, by omega⟩) *
        (e ⟨n - 1, by omega⟩ / e ⟨n, by omega⟩)
    else if i.val = j.val + 1 then
      e ⟨j.val, by omega⟩ / e ⟨i.val, by omega⟩
    else 0

theorem trop_companion_similarity {n : ℕ} (_hn : 1 ≤ n)
    (atilde e : Fin (n + 1) → ℂ)
    (he : ∀ k, e k ≠ 0) (han : atilde ⟨n, by omega⟩ ≠ 0) :
    let a : Fin (n + 1) → ℂ := fun k => atilde k * e k
    let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => e ⟨i.val, by omega⟩)
    D * tropCompanion atilde e = frobeniusCompanion a * D := by
  intro a D
  ext i j
  simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal,
             tropCompanion, frobeniusCompanion, Matrix.of_apply, a]
  by_cases hj : j.val = n - 1
  · simp only [hj, ↓reduceIte]
    have hei := he ⟨i.val, by omega⟩
    have hen := he ⟨n, by omega⟩
    field_simp [hei, hen, han]
  · simp only [hj, ↓reduceIte]
    by_cases hij : i.val = j.val + 1
    · simp only [hij, ↓reduceIte, one_mul]
      have hej1 : e ⟨j.val + 1, by omega⟩ ≠ 0 := he _
      field_simp [hej1]
    · simp only [hij, ↓reduceIte, mul_zero, zero_mul]

/-- Anti-diagonal reversal permutation matrix `J_n` with `(J_n)_{i,j} = 1` iff `i + j = n - 1`. -/
def reversalMat (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i.val + j.val = n - 1 then 1 else 0

/-- **Graded Tropically-Balanced Hessenberg Companion Matrix**:
`M_trop^graded = J_n * (tropCompanion atilde e)ᵀ * J_n`, whose first row holds
`-(ã_{n-1-j} / ã_n) * (e_{n-1} / e_n)` and whose subdiagonal holds
`r_{n-k} = e_{n-1-k} / e_{n-k}` in monotonically *decreasing* order! -/
noncomputable def gradedTropCompanion {n : ℕ} (atilde : Fin (n + 1) → ℂ) (e : Fin (n + 1) → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if i.val = 0 then
      -(atilde ⟨n - 1 - j.val, by omega⟩ / atilde ⟨n, by omega⟩) *
        (e ⟨n - 1, by omega⟩ / e ⟨n, by omega⟩)
    else if i.val = j.val + 1 then
      e ⟨n - 1 - i.val, by omega⟩ / e ⟨n - i.val, by omega⟩
    else 0

/-- Exact matrix anti-transpose identity:
`gradedTropCompanion atilde e = J_n * (tropCompanion atilde e)ᵀ * J_n`!
Since `J_n² = I` and `det(λI - Mᵀ) = det(λI - M)`, `gradedTropCompanion` is
isospectral to `frobeniusCompanion a` while remaining upper Hessenberg. -/
theorem graded_trop_anti_transpose {n : ℕ} (atilde e : Fin (n + 1) → ℂ) :
    gradedTropCompanion atilde e =
      reversalMat n * (tropCompanion atilde e)ᵀ * reversalMat n := by
  ext i j
  have hmul : (reversalMat n * (tropCompanion atilde e)ᵀ * reversalMat n) i j =
      tropCompanion atilde e ⟨n - 1 - j.val, by omega⟩ ⟨n - 1 - i.val, by omega⟩ := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, reversalMat, Matrix.of_apply]
    have hi_rev : ∀ k : Fin n, (if i.val + k.val = n - 1 then (1 : ℂ) else 0) =
        if k = ⟨n - 1 - i.val, by omega⟩ then 1 else 0 := fun k => by
      have hi := i.isLt; have hk := k.isLt
      by_cases h : k = ⟨n - 1 - i.val, by omega⟩
      · rw [h]; simp only [↓reduceIte]; split_ifs <;> [rfl; omega]
      · simp only [h, ↓reduceIte]; split_ifs with heq
        · exact absurd (Fin.ext (by dsimp; omega)) h
        · rfl
    have hj_rev : ∀ l : Fin n, (if l.val + j.val = n - 1 then (1 : ℂ) else 0) =
        if l = ⟨n - 1 - j.val, by omega⟩ then 1 else 0 := fun l => by
      have hj := j.isLt; have hl := l.isLt
      by_cases h : l = ⟨n - 1 - j.val, by omega⟩
      · rw [h]; simp only [↓reduceIte]; split_ifs <;> [rfl; omega]
      · simp only [h, ↓reduceIte]; split_ifs with heq
        · exact absurd (Fin.ext (by dsimp; omega)) h
        · rfl
    simp_rw [hi_rev, hj_rev]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
               Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hmul]
  simp only [gradedTropCompanion, tropCompanion, Matrix.of_apply]
  have hi := i.isLt; have hj := j.isLt
  by_cases hi0 : i.val = 0
  · simp only [hi0, Nat.sub_zero, ↓reduceIte]
  · have hni : ¬(n - 1 - i.val = n - 1) := by omega
    simp only [hi0, hni, ↓reduceIte]
    by_cases hij : i.val = j.val + 1
    · have hij' : n - 1 - j.val = n - 1 - i.val + 1 := by omega
      simp only [hij, hij', ↓reduceIte]
      congr 2; ext; dsimp; omega
    · have hij' : ¬(n - 1 - j.val = n - 1 - i.val + 1) := by omega
      simp only [hij, hij', ↓reduceIte]

/-- **Monotone-Decreasing Graded Subdiagonal Property**:
For any discrete concave log-envelope `g`, the subdiagonal entries
`r_{n-k} = exp(g(n-1-k) - g(n-k) - s)` of `gradedTropCompanion` satisfy
`r_{n-k₂} ≤ r_{n-k₁}` for all `1 ≤ k₁ ≤ k₂ < n`, placing the smallest
tropical radii at the bottom-right where Francis QR shifts and deflates first! -/
theorem graded_trop_monotone_subdiag {n : ℕ} {g : ℕ → ℝ} (hg : IsDiscreteConcave n g)
    (s : ℝ) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk12 : k₁ ≤ k₂) (hk₂ : k₂ < n) :
    Real.exp (g (n - 1 - k₂) - g (n - k₂) - s) ≤
      Real.exp (g (n - 1 - k₁) - g (n - k₁) - s) := by
  apply Real.exp_le_exp.mpr
  have hshift := concave_diff_shift hg (n - 1 - k₂) (n - 1 - k₁) 1 (by omega) (by omega)
  have e1 : n - 1 - k₂ + 1 = n - k₂ := by omega
  have e2 : n - 1 - k₁ + 1 = n - k₁ := by omega
  rw [e1, e2] at hshift
  linarith

/-! ## Error propagation through a split tree -/

/-- The error in a weighted product coefficient is bounded by
the residual, a term linear in the child error `η` with coefficient `κ`,
and a quadratic term `(∑ x ∈ S, Γ x) η²`. -/
theorem stage1_split_inductive_step {ι : Type*} (S : Finset ι)
    (Γ : ι → ℝ) (hΓ : ∀ x ∈ S, 0 ≤ Γ x)
    (u v du dv : ι → ℂ) (atilde : ℂ) (r_max κ η : ℝ)
    (hres : ‖atilde - ∑ x ∈ S, (Γ x : ℂ) * (u x * v x)‖ ≤ r_max)
    (hkap : ∑ x ∈ S, Γ x * (‖u x‖ + ‖v x‖) ≤ κ)
    (hdu : ∀ x ∈ S, ‖du x‖ ≤ η) (hdv : ∀ x ∈ S, ‖dv x‖ ≤ η) (hη : 0 ≤ η) :
    ‖atilde - ∑ x ∈ S, (Γ x : ℂ) * ((u x + du x) * (v x + dv x))‖ ≤
      r_max + κ * η + (∑ x ∈ S, Γ x) * η ^ 2 := by
  have hdecomp :
      atilde - ∑ x ∈ S, (Γ x : ℂ) * ((u x + du x) * (v x + dv x)) =
      (atilde - ∑ x ∈ S, (Γ x : ℂ) * (u x * v x)) -
      ∑ x ∈ S, (Γ x : ℂ) * (u x * dv x + du x * v x + du x * dv x) := by
    rw [sub_sub, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [hdecomp]
  have htri := norm_sub_le
    (atilde - ∑ x ∈ S, (Γ x : ℂ) * (u x * v x))
    (∑ x ∈ S, (Γ x : ℂ) * (u x * dv x + du x * v x + du x * dv x))
  have hsum_le :
      ‖∑ x ∈ S, (Γ x : ℂ) * (u x * dv x + du x * v x + du x * dv x)‖ ≤
        κ * η + (∑ x ∈ S, Γ x) * η ^ 2 := by
    calc ‖∑ x ∈ S, (Γ x : ℂ) * (u x * dv x + du x * v x + du x * dv x)‖
        ≤ ∑ x ∈ S, ‖(Γ x : ℂ) * (u x * dv x + du x * v x + du x * dv x)‖ := norm_sum_le _ _
      _ ≤ ∑ x ∈ S, (Γ x * (‖u x‖ + ‖v x‖) * η + Γ x * η ^ 2) := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hΓ x hx)]
          have h1 : ‖u x * dv x + du x * v x + du x * dv x‖ ≤
              ‖u x‖ * ‖dv x‖ + ‖du x‖ * ‖v x‖ + ‖du x‖ * ‖dv x‖ := by
            calc ‖u x * dv x + du x * v x + du x * dv x‖
                ≤ ‖u x * dv x + du x * v x‖ + ‖du x * dv x‖ := norm_add_le _ _
              _ ≤ ‖u x * dv x‖ + ‖du x * v x‖ + ‖du x * dv x‖ := by
                  linarith [norm_add_le (u x * dv x) (du x * v x)]
              _ = ‖u x‖ * ‖dv x‖ + ‖du x‖ * ‖v x‖ + ‖du x‖ * ‖dv x‖ := by
                  simp
          have h2 : ‖u x‖ * ‖dv x‖ + ‖du x‖ * ‖v x‖ + ‖du x‖ * ‖dv x‖ ≤
              (‖u x‖ + ‖v x‖) * η + η ^ 2 := by
            have ha := mul_le_mul_of_nonneg_left (hdv x hx) (norm_nonneg (u x))
            have hb := mul_le_mul_of_nonneg_right (hdu x hx) (norm_nonneg (v x))
            have hc := mul_le_mul (hdu x hx) (hdv x hx) (norm_nonneg (dv x)) hη
            nlinarith
          have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) (hΓ x hx)
          linarith
      _ = (∑ x ∈ S, Γ x * (‖u x‖ + ‖v x‖)) * η + (∑ x ∈ S, Γ x) * η ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ κ * η + (∑ x ∈ S, Γ x) * η ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_right hkap hη]
  linarith

/-- A binary split tree labelled by normalized errors.
`SplitTree.Certified` specifies separate bounds at leaves and branches. -/
inductive SplitTree where
  | leaf (err : ℝ) : SplitTree
  | node (err : ℝ) (left right : SplitTree) : SplitTree

def SplitTree.depth : SplitTree → ℕ
  | .leaf _ => 0
  | .node _ l r => 1 + max l.depth r.depth

def SplitTree.rootErr : SplitTree → ℝ
  | .leaf e => e
  | .node e _ _ => e

def SplitTree.Certified (η_leaf r_max κ : ℝ) : SplitTree → Prop
  | .leaf e => e ≤ η_leaf
  | .node e l r =>
      e ≤ r_max + κ * max l.rootErr r.rootErr ∧
      l.Certified η_leaf r_max κ ∧ r.Certified η_leaf r_max κ

/-- For a certified tree of depth `ℓ` with `κ ≥ 1`, the root error is
at most `κ ^ ℓ * η_leaf + r_max * ∑_{j < ℓ} κ ^ j`. The hypothesis
`T.Certified` supplies the recurrence at each internal node. -/
theorem stage1_tree_bound (T : SplitTree) (η_leaf r_max κ : ℝ)
    (hη : 0 ≤ η_leaf) (hr : 0 ≤ r_max) (hκ : 1 ≤ κ)
    (hcert : T.Certified η_leaf r_max κ) :
    T.rootErr ≤ κ ^ T.depth * η_leaf + r_max * ∑ j ∈ Finset.range T.depth, κ ^ j := by
  induction T with
  | leaf e =>
    simpa [SplitTree.rootErr, SplitTree.depth, SplitTree.Certified] using hcert
  | node e l r ihl ihr =>
    rcases hcert with ⟨he, hl, hr_cert⟩
    have bl := ihl hl
    have br := ihr hr_cert
    set d := max l.depth r.depth
    have mono : ∀ m ≤ d,
        κ ^ m * η_leaf + r_max * ∑ j ∈ Finset.range m, κ ^ j ≤
        κ ^ d * η_leaf + r_max * ∑ j ∈ Finset.range d, κ ^ j := by
      intro m hmd
      have hp : κ ^ m ≤ κ ^ d := pow_le_pow_right₀ hκ hmd
      have hs : ∑ j ∈ Finset.range m, κ ^ j ≤ ∑ j ∈ Finset.range d, κ ^ j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmd) ?_
        intro j _ _; exact pow_nonneg (by linarith) j
      have h1 := mul_le_mul_of_nonneg_right hp hη
      have h2 := mul_le_mul_of_nonneg_left hs hr
      linarith
    have hmax : max l.rootErr r.rootErr ≤
        κ ^ d * η_leaf + r_max * ∑ j ∈ Finset.range d, κ ^ j :=
      max_le (le_trans bl (mono l.depth (le_max_left _ _)))
             (le_trans br (mono r.depth (le_max_right _ _)))
    have hstep : r_max + κ * max l.rootErr r.rootErr ≤
        κ ^ (1 + d) * η_leaf + r_max * ∑ j ∈ Finset.range (1 + d), κ ^ j := by
      have hmul := mul_le_mul_of_nonneg_left hmax (by linarith : 0 ≤ κ)
      have hgeom : 1 + κ * ∑ j ∈ Finset.range d, κ ^ j = ∑ j ∈ Finset.range (1 + d), κ ^ j := by
        rw [Nat.add_comm 1 d, Finset.sum_range_succ']
        simp only [pow_zero, Finset.mul_sum]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ']
      have hpow : κ * κ ^ d = κ ^ (1 + d) := by
        rw [Nat.add_comm 1 d, pow_succ']
      calc r_max + κ * max l.rootErr r.rootErr
          ≤ r_max + κ * (κ ^ d * η_leaf + r_max * ∑ j ∈ Finset.range d, κ ^ j) := by linarith
        _ = (κ * κ ^ d) * η_leaf + r_max * (1 + κ * ∑ j ∈ Finset.range d, κ ^ j) := by ring
        _ = κ ^ (1 + d) * η_leaf + r_max * ∑ j ∈ Finset.range (1 + d), κ ^ j := by
            rw [hpow, hgeom]
    simpa [SplitTree.rootErr, SplitTree.depth] using le_trans he hstep

end CertifiedRoots.TropicalStage1
