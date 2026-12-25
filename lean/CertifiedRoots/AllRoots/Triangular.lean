import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-! A Frobenius bound for operators diagonalized by evaluation.
We only need Bessel's inequality for the orthonormalized evaluation vectors. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Sparse
open Finset InnerProductSpace
open scoped ComplexConjugate InnerProductSpace

abbrev Mat (n : ℕ) := EuclideanSpace ℂ (Fin n × Fin n)
abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin n)
variable {n : ℕ}

def act (M : Mat n) (x : Vec n) : Vec n :=
  WithLp.toLp 2 (fun c => ∑ t, M (c,t) * x t)

private lemma act_add (M : Mat n) (x y : Vec n) : act M (x+y) = act M x + act M y := by
  ext
  simp [act,mul_add,sum_add_distrib]

private lemma act_smul (M : Mat n) (a : ℂ) (x : Vec n) : act M (a • x) = a • act M x := by
  ext
  simp [act,mul_left_comm _ a,mul_sum]

private theorem diagonal (M : Mat n) (v : Fin n → Vec n) (e : Fin n → ℂ)
    (ind : LinearIndependent ℂ v) (eig : ∀ i, act M (v i) = e i • v i) (i : Fin n) :
    ‖e i‖ ≤ ‖act M (gramSchmidtNormed ℂ v i)‖ := by
  let u := gramSchmidtNormed ℂ v i
  have hu : ‖u‖ = 1 := (gramSchmidtNormed_orthonormal ind).1 i
  have mem : u ∈ Submodule.span ℂ (v '' Set.Iic i) :=
    Submodule.smul_mem _ _ (gramSchmidt_mem_span ℂ v le_rfl)
  have h : ⟪u, act M u⟫_ℂ = e i * ⟪u,u⟫_ℂ := by
    suffices ∀ x ∈ Submodule.span ℂ (v '' Set.Iic i),
        ⟪u, act M x⟫_ℂ = e i * ⟪u,x⟫_ℂ from this u mem
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,hj,rfl⟩ := hx
      rw [eig,inner_smul_right]
      rcases (Set.mem_Iic.mp hj).eq_or_lt with rfl|lt
      · rfl
      · simp [u,gramSchmidtNormed,inner_smul_left,gramSchmidt_inv_triangular ℂ v lt]
    | zero =>
      have h : act M 0 = 0 := by ext; simp [act]
      simp [h]
    | add x y _ _ a b => rw [act_add,inner_add_right,inner_add_right,a,b,mul_add]
    | smul a x _ b => rw [act_smul,inner_smul_right,inner_smul_right,b,mul_left_comm]
  have le := norm_inner_le_norm (𝕜:=ℂ) u (act M u)
  rw [h,inner_self_eq_norm_sq_to_K,hu] at le
  simpa using le

theorem frobenius (M : Mat n) (r e : Fin n → ℂ) (hr : Function.Injective r)
    (eig : ∀ (i c : Fin n), ∑ t : Fin n, M (c,t) * (r i)^t.val = e i * (r i)^c.val) :
    ∑ i, ‖e i‖^2 ≤ ‖M‖^2 := by
  let v : Fin n → Vec n := fun i => WithLp.toLp 2 fun t => (r i)^t.val
  have ind : LinearIndependent ℂ v := by
    have h := Matrix.linearIndependent_rows_of_det_ne_zero
      (Matrix.det_vandermonde_ne_zero_iff.mpr hr)
    exact h.map' (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toLinearMap
      (LinearMap.ker_eq_bot.mpr (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.injective)
  let u := gramSchmidtNormed ℂ v
  have hu : Orthonormal ℂ u := gramSchmidtNormed_orthonormal ind
  have ev : ∀ i, act M (v i) = e i • v i := by
    intro i
    apply (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).injective
    exact funext (eig i)
  calc
    _ ≤ ∑ i, ‖act M (u i)‖^2 := sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (diagonal M v e ind ev i) _
    _ ≤ ‖M‖^2 := by
      simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
      rw [sum_comm]
      apply sum_le_sum
      intro c _
      let y : Vec n := WithLp.toLp 2 fun t => conj (M (c,t))
      have eq (i) : ‖act M (u i) c‖ = ‖⟪u i,y⟫_ℂ‖ := by
        rw [norm_inner_symm,PiLp.inner_apply]
        simp [act,y,RCLike.inner_apply,mul_comm]
      simp_rw [eq]
      refine (hu.sum_inner_products_le y).trans_eq ?_
      simp [EuclideanSpace.norm_sq_eq,y]

end CertifiedRoots.AllRoots.Sparse
