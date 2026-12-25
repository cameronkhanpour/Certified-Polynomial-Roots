import CertifiedRoots.AllRoots.Driver

/-! Lower error bounds for the paired scalar kernel. A disjoint
reduction tree allows any order of the nonnegative summands. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Paired
open Finset
variable {n : ℕ}

def u := (1:ℝ)/2^53
def guard := 1+(1:ℝ)/2^26
def lower (x y : ℝ) := (1-u)*x ≤ y

inductive Squares (e : Fin n → ℝ) : Finset (Fin n) → ℝ → Prop where
  | empty : Squares e ∅ 0
  | term (i : Fin n) {x : ℝ} (h : lower (e i ^ 2) x) : Squares e {i} x
  | add {s t : Finset (Fin n)} {x y z : ℝ}
      (ns : s.Nonempty) (nt : t.Nonempty)
      (left : Squares e s x) (right : Squares e t y) (sep : Disjoint s t)
      (h : lower (x+y) z) : Squares e (s ∪ t) z

private lemma attenuate (s t : ℕ) (h : 1+s ≤ t) :
    1-(t:ℝ)*u ≤ (1-u)*(1-s*u) := by
  have hs : 1+(s:ℝ) ≤ t := by exact_mod_cast h
  unfold u; linarith [Nat.cast_nonneg (α:=ℝ) s]

theorem Squares.bound {e : Fin n → ℝ} {s : Finset (Fin n)} {x : ℝ}
    (r : Squares e s x) : (1-s.card*u)*(∑ i ∈ s, (e i)^2) ≤ x := by
  induction r with
  | empty => simp
  | term i h => simpa [lower] using h
  | @add s t x y z ns nt l r sep h il ir =>
    rw [sum_union sep,card_union_of_disjoint sep]
    apply le_trans _ h
    rw [mul_add,mul_add]
    apply add_le_add
    · refine le_trans (mul_le_mul_of_nonneg_right (attenuate s.card _
        (by have := card_pos.mpr nt; omega)) (by positivity)) ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left il (by norm_num [u])
    · refine le_trans (mul_le_mul_of_nonneg_right (attenuate t.card _
        (by have := card_pos.mpr ns; omega)) (by positivity)) ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ir (by norm_num [u])

theorem scalar {e : Fin n → ℝ} {x y a D : ℝ} (hn : n ≤ 2^20)
    (s : Squares e univ x) (root : lower (Real.sqrt x) y)
    (scale : lower (guard*(2*((n:ℝ)+1))) a) (final : lower (a*y) D) :
    0 ≤ D ∧ 4*((n:ℝ)+1)^2 * ∑ i, (e i)^2 ≤ D^2 := by
  let E := ∑ i, (e i)^2
  let k := 1-(1:ℝ)/2^32
  have hk : 0 < k := by norm_num [k]
  have hu : 0 < 1-u := by norm_num [u]
  have he : 0 ≤ E := by unfold E; positivity
  have h := s.bound
  rw [card_univ,Fintype.card_fin] at h
  have rel : k^2*E ≤ x := by
    have : (n:ℝ) ≤ 2^20 := by exact_mod_cast hn
    exact (mul_le_mul_of_nonneg_right (by unfold k u; linarith) he).trans h
  have ht := Real.sqrt_le_sqrt rel
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hk.le] at ht
  have hy := (mul_le_mul_of_nonneg_left ht hu.le).trans root
  have hg : 0 < guard := by norm_num [guard]
  have hh : 2*((n:ℝ)+1)*Real.sqrt E ≤ D := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left
      (mul_le_mul scale hy (by positivity) ((show 0 ≤ (1-u)*(guard*(2*((n:ℝ)+1))) by
        positivity).trans scale)) hu.le).trans final)
    have fac : 1 ≤ guard*(1-u)^3*k := by norm_num [k,u,guard]
    exact (le_mul_of_one_le_left (by positivity) fac).trans_eq (by ring)
  refine ⟨(by positivity : 0 ≤ 2*((n:ℝ)+1)*Real.sqrt E).trans hh,?_⟩
  have h2 := pow_le_pow_left₀ (by positivity) hh 2
  rwa [mul_pow,Real.sq_sqrt he,mul_pow,show (2:ℝ)^2 = 4 by norm_num] at h2

end CertifiedRoots.AllRoots.Paired
