import CertifiedRoots.DyadicRecovery.Later

/-!
# Budget for the exact disk polynomial

A common binary scaling of all coefficients cancels. The lower and
upper powers of two here apply to the maximum component, measured
before the two endpoint changes.
-/

namespace CertifiedRoots.DyadicRecovery.Endpoint

open Polynomial Finset

noncomputable section

variable (a : Plan.Input) {p : ℂ[X]}

def peak (z : ℂ) := max |z.re| |z.im|

def Spread (a : Plan.Input) (p : ℂ[X]) : Prop :=
  ∀ b j, j ≤ a.n → 2 * ‖p.coeff j / p.coeff (index b a.n 0)‖ ≤ (2:ℝ)^a.τ

lemma from_exponents {u v : ℕ} (hv : 1 ≤ v) (hu : v ≤ u)
    (hτ : a.τ = u - v + 3)
    (A : ℝ) (hA : 0 < A)
    (hi : ∀ j ≤ a.n, A * peak (p.coeff j) ≤ 2^u)
    (lo : ∀ b, 2^(v-1) ≤ A * peak (p.coeff (index b a.n 0))) :
    Spread a p := by
  intro b j hj
  have h₀ : 2^(v-1) ≤ A * ‖p.coeff (index b a.n 0)‖ :=
    (lo b).trans (mul_le_mul_of_nonneg_left
      (max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)) hA.le)
  have h₁ : A*‖p.coeff j‖ ≤ 2*(2:ℝ)^u := by
    apply (mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im _) hA.le).trans
    have h := hi j hj
    unfold peak at h
    rw [mul_add]
    linarith [mul_le_mul_of_nonneg_left (le_max_left |(p.coeff j).re| |(p.coeff j).im|) hA.le,
      mul_le_mul_of_nonneg_left (le_max_right |(p.coeff j).re| |(p.coeff j).im|) hA.le]
  have hn : 0 < ‖p.coeff (index b a.n 0)‖ :=
    pos_of_mul_pos_right ((by positivity : (0:ℝ) < 2^(v-1)).trans_le h₀) hA.le
  rw [norm_div,← mul_div_assoc,div_le_iff₀ hn]
  apply le_of_mul_le_mul_left _ hA
  have eq : (2:ℝ)^a.τ * 2^(v-1) = 4*2^u := by
    rw [← pow_add,show a.τ+(v-1) = 2+u by omega,pow_add]
    norm_num
  linarith [mul_le_mul_of_nonneg_left h₀ (by positivity : (0:ℝ) ≤ 2^a.τ)]

variable {g : ℕ} {i j : ℤ}

lemma mass (hi : valid g i) (hj : valid g j) (h : Spread a p) (b : Bool) :
    (∑ k ∈ range (a.n+1), ‖row p a.n (delta a g false i) (delta a g true j) b k‖) *
        (a.n:ℝ)^2 ≤ 2^a.C g := by
  have he (k : ℕ) (hk : k ∈ range (a.n+1)) :
      ‖row p a.n (delta a g false i) (delta a g true j) b k‖ ≤ 2^a.τ := by
    obtain ⟨h0,h1⟩ := perturbed a hi hj (index b a.n k)
    have h2 := h1.trans (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
    have hk' : index b a.n k ≤ a.n := by
      have := mem_range.mp hk
      unfold index
      split <;> omega
    rw [row,scaled,mul_div_assoc,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
    exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans (h b _ hk')
  have hn : (a.n:ℝ)+1 ≤ 2^a.n.size := by exact_mod_cast Nat.lt_size_self a.n
  have hn' : (a.n:ℝ) ≤ 2^a.n.size := by linarith
  have hD : a.n.size + a.τ + a.n.size*2 ≤ a.C g := by
    unfold Plan.Input.C
    split <;> omega
  calc
    _ ≤ ((a.n:ℝ)+1)*2^a.τ * (a.n:ℝ)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      simpa [nsmul_eq_mul] using sum_le_sum he
    _ ≤ 2^a.n.size*2^a.τ*((2:ℝ)^a.n.size)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hn (by positivity))
        (pow_le_pow_left₀ (by positivity) hn' 2) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← pow_mul,← pow_add,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hD

end
end CertifiedRoots.DyadicRecovery.Endpoint
