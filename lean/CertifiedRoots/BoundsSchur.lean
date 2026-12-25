import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-!
# An eigenvalue square sum bound for a diagonalizable matrix
-/

noncomputable section
namespace CertifiedRoots.Bounds.Schur
open Finset
open Matrix InnerProductSpace
open scoped Matrix ComplexConjugate
variable {n : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def mass (A : Mat n) := ∑ i, ∑ j, ‖A i j‖^2

lemma trace_mass (A : Mat n) : trace (A * star A) = (mass A:ℂ) := by
  rw [trace,mass]
  simp only [Matrix.diag_apply,Matrix.mul_apply,star_eq_conjTranspose,conjTranspose_apply,
    Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_sum,
    Complex.ofReal_pow]

lemma mass_change (A U : Mat n) (hu : U * star U = 1) :
    mass (star U * A * U) = mass A := by
  apply Complex.ofReal_injective
  rw [← trace_mass,← trace_mass, star_mul,star_mul,star_star]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (star U * A) U,hu, Matrix.mul_one,
    trace_mul_comm _ U]
  simp only [← Matrix.mul_assoc,hu, Matrix.one_mul]

lemma triangular {T R : Mat n} (u : R.IsUpperTriangular)
    (hn : R.det ≠ 0) {d : Fin n → ℂ} (h : T * R = R * diagonal d)
    (i j : Fin n) (hij : j ≤ i) : T i j = if i = j then d j else 0 := by
  rw [det_of_isUpperTriangular u] at hn
  have hd (j : Fin n) : R j j ≠ 0 := fun e => hn (prod_eq_zero (mem_univ j) e)
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have eq : (T * R) i j = (R * diagonal d) i j := congrArg (fun X : Mat n => X i j) h
    rw [Matrix.mul_apply,Matrix.mul_diagonal,sum_eq_single j] at eq
    · apply mul_right_cancel₀ (hd j)
      rw [eq]
      split_ifs with hx
      · rw [hx,mul_comm]
      rw [u (lt_of_le_of_ne hij (Ne.symm hx)),zero_mul,zero_mul]
    · intro k _ hne
      rcases lt_or_gt_of_ne hne with hk|hk
      · rw [ih _ hk (le_trans hk.le hij), ite_eq_right (ne_of_gt (lt_of_lt_of_le hk hij)),zero_mul]
      rw [u hk,mul_zero]
    simp



lemma attached {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (e b : OrthonormalBasis (Fin n) ℂ E)
    (v : Fin n → E) (h : (b.toBasis.toMatrix v).IsUpperTriangular) :
    ∃ U R : Mat n, U * star U = 1 ∧ R.IsUpperTriangular ∧ U * R = e.toBasis.toMatrix v := by
  refine ⟨e.toBasis.toMatrix b,b.toBasis.toMatrix v,?_,h,?_⟩
  · exact Matrix.mem_unitaryGroup_iff.mp (e.toMatrix_orthonormalBasis_mem_unitary b)
  exact Module.Basis.toMatrix_mul_toMatrix e.toBasis b.toBasis v

lemma gram {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (e : OrthonormalBasis (Fin n) ℂ E)
    (hd : Module.finrank ℂ E = Fintype.card (Fin n)) (v : Fin n → E) :
    ∃ U R : Mat n, U * star U = 1 ∧ R.IsUpperTriangular ∧ U * R = e.toBasis.toMatrix v :=
  attached e _ v (gramSchmidtOrthonormalBasis_inv_isUpperTriangular hd v)

lemma qr (B : Mat n) :
    ∃ U R : Mat n, U * star U = 1 ∧ R.IsUpperTriangular ∧ U * R = B := by
  let v : Fin n → EuclideanSpace ℂ (Fin n) := fun j => WithLp.toLp 2 (fun i => B i j)
  let e := EuclideanSpace.basisFun (Fin n) ℂ
  have hB : e.toBasis.toMatrix v = B := by
    ext i j
    rw [Module.Basis.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply]
    exact EuclideanSpace.basisFun_repr (Fin n) ℂ (v j) i
  have h := gram e finrank_euclideanSpace v
  rw [hB] at h
  exact h



theorem bound {A B : Mat n} {d : Fin n → ℂ} (hb : B.det ≠ 0)
    (h : A * B = B * diagonal d) :
    ∑ i, ‖d i‖^2 ≤ mass A := by
  obtain ⟨U,R,hu,hr,hb'⟩ := qr B
  rw [← hb',det_mul] at hb
  have hn := right_ne_zero_of_mul hb
  have hu' : star U * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_unitaryGroup_iff.mpr hu)
  have he : star U * A * U * R = R * diagonal d := by
    rw [Matrix.mul_assoc _ U R,hb',Matrix.mul_assoc,h,← Matrix.mul_assoc,← hb',
        ← Matrix.mul_assoc,hu',Matrix.one_mul]
  rw [← mass_change A U hu]
  unfold mass
  apply sum_le_sum
  intro i _
  have hdiag := triangular hr hn he i i le_rfl
  rw [ite_eq_left rfl] at hdiag
  rw [← hdiag]
  exact single_le_sum (f:=fun j => ‖(star U * A * U) i j‖^2)
    (by intros;positivity) (mem_univ i)

end CertifiedRoots.Bounds.Schur
