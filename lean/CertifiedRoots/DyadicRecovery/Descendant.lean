import CertifiedRoots.DyadicRecovery.Shift
import CertifiedRoots.DyadicRecovery.Words

/-!
# One shortened expansion protects an entire block

A small stored constant at a later center need not reflect the
accuracy of the other terms. Use transport in *both* directions
at different radii. A lower bound on the mass then survives each
of the remaining changes of center, including the derivative scale.
-/

namespace CertifiedRoots.DyadicRecovery.Shift

open Finset Polynomial
noncomputable section

def circle (d : ℕ) (r : ℝ) (f : ℕ → ℂ) : ℝ :=
  mass (fun i => r^i) d f

variable {d i j A u : ℕ} {x : ℂ} {t r R S : ℝ}

lemma circle_nonneg (d : ℕ) (hr : 0 ≤ r) (f : ℕ → ℂ) : 0 ≤ circle d r f := by
  unfold circle mass
  exact sum_nonneg fun _ _ => mul_nonneg (components_nonneg _) (pow_nonneg hr _)

lemma move (f : ℕ → ℂ) (d : ℕ) (ht : 0 ≤ t)
    (hr : 0 ≤ r) (hx : t*r+components x ≤ R) :
    circle d r (jet f d x t) ≤ circle d R f := by
  unfold circle mass
  calc
    _ ≤ ∑ j ∈ range (d+1), ∑ i ∈ range (d+1),
          components (f i)*(t^j*components x^(i-j)*(i.choose j:ℝ)*r^j) := by
      refine sum_le_sum fun j _ => ?_
      unfold jet
      refine (mul_le_mul_of_nonneg_right (components_sum _) (pow_nonneg hr j)).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_assoc (components (f i))]
      exact mul_le_mul_of_nonneg_right (single _ _ _ _ ht) (pow_nonneg hr j)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i hi => ?_
      rw [← mul_sum]
      have hid := Nat.le_of_lt_succ (mem_range.mp hi)
      have he := plain (h:=t) (r:=r) (components x) hid
      unfold row at he
      rw [he]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg (mul_nonneg ht hr) (components_nonneg _)) hx _)
        (components_nonneg _)

lemma unshift (d : ℕ) (f : ℕ → ℂ) (x : ℂ) (hi : i ∈ range (d+1)) :
    jet (jet f d x 1) d (-x) 1 i = f i := by
  have he : model (jet (jet f d x 1) d (-x) 1) d = model f d := by
    rw [model_jet,model_jet,comp_assoc]
    simp
  have h := congrArg (fun p : ℂ[X] => p.coeff i) he
  simpa only [Graeffe.model_coeff _ hi] using h

lemma two_circles (d : ℕ) (f : ℕ → ℂ) (hx : components x ≤ 1) :
    circle d 1 f ≤ circle d 2 (jet f d x 1) ∧
    circle d 4 (jet f d x 1) ≤ circle d 128 f := by
  constructor
  · have hn : components (-x) = components x := by simp [components]
    refine le_trans ?_ (move (jet f d x 1) d (t:=1) (r:=1) (x:=-x)
      (by norm_num) (by norm_num) (by linarith))
    unfold circle mass
    exact sum_le_sum fun i hi => by rw [unshift _ _ _ hi]
  · exact move f d (by norm_num) (by norm_num) (by linarith)

lemma retained (i A j : ℕ) :
    (2:ℝ)^i ≤ 4^i/2^(A+4) + 2^((j+7)*(A+3))*(1/2^(j+6))^i := by
  by_cases h : A+4 ≤ i
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [le_div_iff₀ (by positivity),← pow_add,show (4:ℝ) = 2^2 by norm_num,
      ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [div_pow,one_pow,← pow_mul,← mul_div_assoc,mul_one,
      le_div_iff₀ (by positivity),← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    have hi : i ≤ A+3 := by omega
    nlinarith only [hi,Nat.mul_le_mul_left j hi]

lemma lower (f : ℕ → ℂ) (d : ℕ) (hS : 0 ≤ S) (hj : j ≤ u)
    (h₂ : S/2 ≤ circle d 2 f) (h₄ : circle d 4 f ≤ 2^A*S) :
    S ≤ 2^((u+8)*(A+4))*(circle d (1/2^(j+6)) f / 2^j) := by
  let M := circle d (1/2^(j+6)) f
  have hM : 0 ≤ M := circle_nonneg _ (by positivity) _
  have h₁ : circle d 2 f ≤ circle d 4 f / 2^(A+4) + 2^((j+7)*(A+3))*M := by
    unfold M circle mass
    rw [Finset.sum_div,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    refine (mul_le_mul_of_nonneg_left (retained i A j) (components_nonneg (f i))).trans ?_
    exact le_of_eq (by ring)
  have h₃ : circle d 4 f / 2^(A+4) ≤ S/16 := by
    rw [div_le_iff₀ (by positivity),pow_add]
    linarith
  have h₅ : S ≤ 2^((j+7)*(A+3)+j+2)*(M/2^j) := by
    have he : (2:ℝ)^((j+7)*(A+3)+j+2)*(M/2^j) = 4*(2^((j+7)*(A+3))*M) := by
      rw [pow_add,pow_add]
      field_simp
      ring
    rw [he]
    linarith
  exact h₅.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (retained_mass A j u hj)) (by positivity))

lemma distance (a b : ℕ → ℂ) (d : ℕ) (hr : 0 ≤ r) :
    circle d r a ≤ circle d r b + circle d r (fun i => a i-b i) := by
  unfold circle mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr i)
  have h := components_add (b i) (a i-b i)
  rwa [show b i+(a i-b i) = a i by abel] at h

/-- Here f is the clipped row, g the true row before the change of
center. Multiplication by 2^-j is the more demanding derivative case. -/
theorem descendant (f g : ℕ → ℂ) (d : ℕ) (hS : 0 ≤ S) (hj : j ≤ u)
    (hx : components x ≤ 1)
    (h₁ : S/2 ≤ circle d 1 f) (h₂ : circle d 128 f ≤ 2^A*S)
    (h₃ : circle d 32 (fun i => f i-g i) ≤ S/2^((u+8)*(A+4)+1)) :
    S/2^((u+8)*(A+4)+1) ≤ circle d (1/2^(j+6)) (jet g d x 1) / 2^j := by
  let H := (u+8)*(A+4)
  let r := 1/(2:ℝ)^(j+6)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  obtain ⟨ha,hb⟩ := two_circles d f hx
  have hl := lower (jet f d x 1) d hS hj (h₁.trans ha) (hb.trans h₂)
  have hl' : S/2^H ≤ circle d r (jet f d x 1) / 2^j :=
    (div_le_iff₀' (by positivity)).mpr hl
  have hd := distance (jet f d x 1) (jet g d x 1) d hr.le
  have he : (fun i => jet f d x 1 i-jet g d x 1 i) =
      jet (fun i => f i-g i) d x 1 := by
    funext i
    simp only [jet,sub_mul,sum_sub_distrib]
  rw [he] at hd
  have hu := (move (fun i => f i-g i) d (t:=1) (x:=x) (by norm_num) hr.le
    (show 1*r+components x ≤ 32 by linarith)).trans h₃
  have hv := div_le_div_of_nonneg_right (hd.trans (add_le_add le_rfl hu))
    (by positivity : 0 ≤ (2:ℝ)^j)
  rw [add_div] at hv
  have hs : S/2^H = S/2^(H+1)+S/2^(H+1) := by rw [pow_succ]; ring
  have hw := div_le_self (show 0 ≤ S/(2:ℝ)^(H+1) by positivity)
    (show 1 ≤ (2:ℝ)^j by exact one_le_pow₀ (by norm_num))
  change S/2^(H+1) ≤ circle d r (jet g d x 1)/2^j
  change circle d r (jet f d x 1)/2^j ≤ circle d r (jet g d x 1)/2^j+
    S/2^(H+1)/2^j at hv
  linarith only [hl', hv, hs, hw]

end
end CertifiedRoots.DyadicRecovery.Shift
