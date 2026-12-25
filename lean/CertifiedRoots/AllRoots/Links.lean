import CertifiedRoots.AllRoots.BlockError

/-! Affine coordinate changes down the recovery tree. A link keeps track
of the extra factor in the derivative used for shift selection. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Grid
open Polynomial Finset DyadicRecovery DyadicRecovery.Screen DyadicRecovery.Shift Traversal

variable {p q r : ℂ[X]} {d i j : ℕ}

def view (sel : Bool) (p : ℂ[X]) := if sel then derivative p else p

lemma view_degree (sel : Bool) (hp : p.natDegree ≤ d) : (view sel p).natDegree ≤ d := by
  cases sel
  · exact hp
  · exact derivative_degree hp

def Link (p q : ℂ[X]) (j : ℕ) : Prop :=
  ∃ (x : ℂ) (s : ℝ), components x ≤ (1-side j)/64 ∧ side j ≤ s ∧ s ≤ 1 ∧
    q = C (s:ℂ) * shifted p x (side j)

lemma side_add (i j : ℕ) : side (i+j) = side i * side j := by
  simp [side,pow_add,mul_comm]

lemma Link.refl (p : ℂ[X]) : Link p p 0 :=
  ⟨0,1,by simp [components,side],by simp [side],le_rfl,by simp [shifted,side]⟩

lemma Link.trans (h : Link p q i) (g : Link q r j) : Link p r (i+j) := by
  obtain ⟨x,s,hx,hs,hs',rfl⟩ := h
  obtain ⟨y,t,hy,ht,ht',rfl⟩ := g
  rw [Link,side_add]
  refine ⟨x+(side i:ℂ)*y,s*t,?_,mul_le_mul hs ht (side_pos j).le
    ((side_pos i).le.trans hs),(mul_le_of_le_one_left ((side_pos j).le.trans ht) hs').trans ht',?_⟩
  · refine (components_add ..).trans ?_
    rw [positive_scale (side_pos i).le]
    linarith [mul_le_mul_of_nonneg_left hy (side_pos i).le]
  · apply Polynomial.funext
    intro z
    simp only [shifted,eval_mul,eval_C,eval_comp,eval_add,eval_X,Complex.ofReal_mul]
    rw [show x+(side i:ℂ)*(y+side j*z) = x+(side i:ℂ)*y+↑(side i)*↑(side j)*z by ring]
    ring

lemma jet_coeff (hp : p.natDegree ≤ d) (x : ℂ) (t : ℝ) (hi : i ≤ d) :
    (shifted p x t).coeff i = jet p.coeff d x t i := by
  have h := model_jet p.coeff d x t
  rw [model_self hp] at h
  rw [shifted,←h,Graeffe.model_coeff _ (mem_range.mpr (Nat.lt_succ_of_le hi))]

lemma jet_scale (a : ℕ → ℂ) (d : ℕ) (x : ℂ) (t : ℝ) (i : ℕ) :
    jet a d x t i = jet a d x 1 i * (t:ℂ)^i := by
  simp only [jet,sum_mul,Complex.ofReal_one,one_pow]
  apply sum_congr rfl
  intro j _
  ring

lemma Link.desc (h : Link p q j) (hp : p.natDegree ≤ d) :
    ∃ (x : ℂ) (s : ℝ), components x ≤ 1 ∧ 1/2^j ≤ s ∧ s ≤ 1 ∧ Desc q p.coeff d j x s := by
  obtain ⟨x,s,hx,hs,hs',rfl⟩ := h
  refine ⟨x,s,by linarith [side_pos j],hs,hs',?_⟩
  intro i hi
  rw [coeff_C_mul,jet_coeff hp _ _ hi,jet_scale,←mul_assoc]
  simp [side]

lemma link_view (sel : Bool) (p : ℂ[X]) {x : ℂ} (hx : components x ≤ (1-side j)/64) :
    Link (view sel p) (view sel (shifted p x (side j))) j := by
  cases sel
  · exact ⟨x,1,hx,side_le _,le_rfl,by simp [view]⟩
  · refine ⟨x,side j,hx,le_rfl,side_le _,?_⟩
    simp only [view,ite_true,shifted,derivative_comp]
    simp

end CertifiedRoots.AllRoots.Grid
