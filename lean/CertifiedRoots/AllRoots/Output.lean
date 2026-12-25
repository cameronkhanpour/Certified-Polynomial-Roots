import CertifiedRoots.AllRoots.Estimates

/-! One literal list of points and its polynomial, including the
stripped origin factors. Heights are defined by the infimum over
positive radii, without logs, positivity of coefficients, or sorting. -/
noncomputable section
namespace CertifiedRoots.AllRoots

open Finset Polynomial DyadicRecovery DyadicRecovery.Rows FastStage2

def product (c : ℂ) (z : List ℂ) : ℂ[X] :=
  C c * (z.map fun x => X-C x).prod

def heights (n : ℕ) (p : ℂ[X]) (j : ℕ) : Set ℝ :=
  {x | ∃ R : ℝ, 0 < R ∧ ∀ i ≤ n, wt R p i ≤ x * R^j}

def envelope (n : ℕ) (p : ℂ[X]) (j : ℕ) := sInf (heights n p j)

variable {n : ℕ} {p q : ℂ[X]} {ε : ℝ}

theorem Stable.tropical (h : Stable n p q ε) (he : 0 < ε) (j : ℕ) (hj : j ≤ n) :
    ‖(q-p).coeff j‖ ≤ ε * AllRoots.envelope n p j := by
  rw [mul_comm, ← div_le_iff₀ he]
  have hn : (heights n p j).Nonempty := by
    obtain ⟨k,_,hm⟩ := exists_max_image (range (n+1)) (wt 1 p)
      ⟨0,mem_range.mpr (by omega)⟩
    refine ⟨wt 1 p k,1,one_pos,fun i hi => ?_⟩
    simpa using hm i (mem_range.mpr (by omega))
  apply le_csInf hn
  rintro x ⟨R,hr,bound⟩
  have le := h.envelope he.le hr ((pos hr p j).trans (bound j hj)) bound j hj
  rw [wt,← mul_assoc] at le
  rw [div_le_iff₀ he,mul_comm x]
  exact le_of_mul_le_mul_right le (pow_pos hr _)

/-- All bounds are for the identical reconstructed polynomial. -/
structure Correct (n : ℕ) (p : ℂ[X]) (ε : ℝ) (z : List ℂ) : Prop where
  length : z.length = n
  uniform : Stable n p (product (p.coeff n) z) ε
  normwise : two n (product (p.coeff n) z-p) ≤ ε * two n p
  tropical : ∀ j ≤ n, ‖(product (p.coeff n) z-p).coeff j‖ ≤ ε * envelope n p j

theorem correct {z : List ℂ} (len : z.length = n) (he : 0 < ε)
    (h : Stable n p (product (p.coeff n) z) ε) : Correct n p ε z :=
  ⟨len,h,h.normwise he.le,h.tropical he⟩

theorem restore {z : List ℂ} (len : z.length = n) (he : 0 < ε)
    (h : Stable n p (product (p.coeff n) z) ε) (l : ℕ) :
    Correct (n+l) (X^l*p) ε (z ++ List.replicate l 0) := by
  apply correct (by simp [len]) he
  rw [coeff_X_pow_mul]
  convert h.origin l using 1
  simp [product,List.prod_replicate]
  ring

theorem as_list (z : Fin n → ℂ) (c : ℂ) :
    product c (List.ofFn z) = prodPoly c z := by
  simp [product,prodPoly,List.map_ofFn,List.prod_ofFn,Function.comp_def]

theorem monomial (c : ℂ) (l : ℕ) (he : 0 < ε) :
    Correct l (X^l*C c) ε (List.replicate l 0) := by
  apply correct (by simp) he
  have eq : product ((X^l*C c).coeff l) (List.replicate l 0) = X^l*C c := by
    have h : ((X:ℂ[X])^l*C c).coeff l = c := by
      rw [coeff_X_pow_mul']
      simp
    rw [h]
    simp [product,List.prod_replicate]
  rw [eq]
  intro R hr t ht
  have le : -t ≤ 0 := by linarith
  rw [sub_self]
  simp only [excess, wt, coeff_zero, norm_zero, zero_mul,zero_sub,
    max_eq_right le,sum_const_zero]
  exact sum_nonneg fun _ _ => le_max_right _ _

end CertifiedRoots.AllRoots
