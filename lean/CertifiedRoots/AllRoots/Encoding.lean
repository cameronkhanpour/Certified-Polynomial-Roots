import CertifiedRoots.AllRoots.Output
import CertifiedRoots.DyadicRecovery.Index

/-! Representation of returned coordinates and exact multiplicities for
the reconstructed polynomial. These multiplicities need not agree with
those of the input. -/
noncomputable section
namespace CertifiedRoots.AllRoots
open Polynomial DyadicRecovery.Boxes

def Dyadic (z : ℂ) := ∃ k : ℕ, ∃ x y : ℤ, (2:ℂ)^k * z = x + y * Complex.I

theorem zero_dyadic : Dyadic 0 := ⟨0,0,0,by simp⟩

theorem preserved {q : ℂ[X]} {ρ δ : ℝ} (xs : List (Entry q ρ δ))
    (h : ∀ a ∈ xs, Dyadic a.x) (ys : List (Entry q ρ δ))
    (init : ∀ a ∈ ys, Dyadic a.x) :
    ∀ a ∈ xs.foldl insertPoint ys, Dyadic a.x := by
  induction xs generalizing ys with
  | nil => exact init
  | cons b xs ih =>
    rw [List.foldl_cons]
    apply ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold insertPoint
    split
    · exact init
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | old
      · exact h _ (List.mem_cons_self ..)
      · exact init a old

theorem product_spec {c : ℂ} (hc : c ≠ 0) (z : List ℂ) :
    product c z ≠ 0 ∧ (product c z).natDegree = z.length ∧
      (product c z).roots = (z : Multiset ℂ) := by
  induction z with
  | nil => simp [product,hc]
  | cons x xs ih =>
    have eq : product c (x::xs) = (X-C x) * product c xs := by
      simp [product,mul_left_comm]
    rw [eq]
    have hn := X_sub_C_ne_zero x
    have hm := mul_ne_zero hn ih.1
    rw [natDegree_mul hn ih.1,roots_mul hm,roots_X_sub_C,natDegree_X_sub_C,ih.2.1,ih.2.2]
    exact ⟨hm,by simp [add_comm],by simp⟩

end CertifiedRoots.AllRoots
