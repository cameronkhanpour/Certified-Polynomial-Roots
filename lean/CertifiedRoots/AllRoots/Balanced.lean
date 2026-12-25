import CertifiedRoots.AllRoots.IntegerJump

/-! Balanced translation at a single dyadic step. Each level uses one
common power and independent signed convolutions of the upper halves. -/
noncomputable section
namespace CertifiedRoots.AllRoots.IntegerProduct
open Polynomial Finset DyadicRecovery
variable {D : ℕ} {p q : ℂ[X]}

def multiply (D : ℕ) (p q : ℂ[X]) :=
  model (fun i => embed (product D p.coeff q.coeff i)) (2*D)

lemma multiply_whole (D : ℕ) (p q : ℂ[X]) : Whole (multiply D p q) := by
  intro i
  rw [multiply,Grid.coeff_model]
  split
  · exact ⟨_,rfl⟩
  · exact Exact.zero

lemma multiply_eq (hp : Whole p) (hq : Whole q) (dp : p.natDegree ≤ D)
    (dq : q.natDegree ≤ D) : multiply D p q = p*q := by
  ext i
  rw [multiply,Grid.coeff_model]
  split
  case isTrue hi =>
    rw [correct (fun j _ => hp j) (fun j _ => hq j) hi,
      Traversal.model_self dp,Traversal.model_self dq]
  case isFalse hi =>
    exact (coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le ..).trans_lt (by omega))).symm

lemma Whole.add (hp : Whole p) (hq : Whole q) : Whole (p+q) := by
  intro i
  rw [coeff_add]
  exact (hp i).add (hq i)

lemma whole_C {z : ℂ} (h : Exact z) : Whole (C z) := by
  intro i
  rw [coeff_C]
  split
  · exact h
  · exact Exact.zero

def tree (v : ℂ[X]) (x : ℕ → ℂ) : ℕ → ℂ[X] × (ℕ → ℂ[X])
  | 0 => (v,fun i => C (x i))
  | k+1 =>
    let (u,w) := tree v x k
    (multiply (2^k) u u,fun s => w s + multiply (2^k) u (w (s+2^k)))

structure Level (v : ℂ[X]) (x : ℕ → ℂ) (k : ℕ) : Prop where
  power : (tree v x k).1 = v^(2^k)
  powerGrid : Whole (tree v x k).1
  powerCap : (tree v x k).1.natDegree ≤ 2^k
  grid : ∀ s, Whole ((tree v x k).2 s)
  cap : ∀ s, ((tree v x k).2 s).natDegree ≤ 2^k
  formula : ∀ s, (tree v x k).2 s = ∑ i ∈ range (2^k), C (x (s+i))*v^i

lemma balanced {v : ℂ[X]} {x : ℕ → ℂ} (hv : Whole v) (dv : v.natDegree ≤ 1)
    (hx : ∀ i, Exact (x i)) (k : ℕ) : Level v x k := by
  induction k with
  | zero =>
    exact ⟨by simp [tree],hv,dv,fun i => whole_C (hx i),fun i => by simp [tree],by simp [tree]⟩
  | succ k ih =>
    have power := multiply_eq ih.powerGrid ih.powerGrid ih.powerCap ih.powerCap
    have mul (s : ℕ) := multiply_eq ih.powerGrid (ih.grid s) ih.powerCap (ih.cap s)
    constructor
    · simp only [tree,power]
      rw [ih.power,pow_succ (2:ℕ),pow_mul,sq]
    · exact multiply_whole _ _ _
    · simp only [tree,power]
      exact natDegree_mul_le.trans (by have := ih.powerCap; rw [pow_succ]; omega)
    · intro s
      exact (ih.grid s).add (multiply_whole _ _ _)
    · intro s
      simp only [tree,mul]
      apply (natDegree_add_le ..).trans
      have := ih.cap s
      have := ih.cap (s+2^k)
      have := ih.powerCap
      exact max_le (by rw [pow_succ]; omega) (natDegree_mul_le.trans (by rw [pow_succ]; omega))
    · intro s
      simp only [tree,mul]
      simp only [ih.formula,ih.power]
      rw [show 2^(k+1) = 2^k+2^k by rw [pow_succ]; omega,sum_range_add,mul_sum]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [Nat.add_assoc,pow_add]
      ring

end CertifiedRoots.AllRoots.IntegerProduct
