import CertifiedRoots.DyadicRecovery.Packed

/-!
# An arbitrary packed product and its two final comparisons

Each leaf uses a possibly rounded point with a componentwise error
bound U. A join receives the absolute grid step at its own output
scale. The proof allows excessive error budgets. Only a successful
upper comparison has authority to accept.
-/

namespace CertifiedRoots.DyadicRecovery.Packed

open Polynomial Finset FastStage2

noncomputable section

def leaf (c : ℂ) (k : ℕ) := if k=0 then -c else if k=1 then 1 else 0

inductive Product : ℕ → ℂ[X] → (ℕ → ℂ) → ℝ → Prop where
  | one (z c : ℂ) (u : ℝ)
      (hx : |z.re-c.re| ≤ u) (hy : |z.im-c.im| ≤ u) :
      Product 1 (X-C z) (leaf c) (2*u)
  | join {n m : ℕ} {P Q : ℂ[X]} {a b : ℕ → ℂ} {α β : ℝ}
      (l : Product n P a α) (r : Product m Q b β)
      (c : ℕ → ℂ) (step γ : ℝ)
      (rounding : ∀ k ≤ n+m, components (conv a b n m k-c k) ≤ 2*step)
      (error : mass a n*β + mass b m*α + (((n+m)/2:ℕ)+1:ℝ)*(α*β) + 2*step ≤ γ) :
      Product (n+m) (P*Q) c γ

variable {n : ℕ} {P : ℂ[X]} {c : ℕ → ℂ} {E : ℝ}

theorem Product.bounds (v : Product n P c E) :
    P.natDegree ≤ n ∧ 0 ≤ E ∧ ∀ j ≤ n, components (P.coeff j-c j) ≤ E := by
  induction v with
  | one z a u hx hy =>
    have h := (abs_nonneg _).trans hx
    refine ⟨by simp, by positivity, ?_⟩
    intro j hj
    interval_cases j
    · simp only [leaf,ite_true,coeff_sub,coeff_X_zero,coeff_C_zero,zero_sub,
        neg_sub_neg,components,Complex.sub_re,Complex.sub_im]
      rw [abs_sub_comm,abs_sub_comm a.im]
      linarith
    · simpa [leaf,components] using (by linarith : 0 ≤ 2*u)
  | @join n m P Q a b α β l r d step γ hr he hl hq =>
    obtain ⟨hd,hα,ha⟩ := hl
    obtain ⟨hf,hβ,hb⟩ := hq
    have err (k : ℕ) (hk : k ≤ n+m) : components ((P*Q).coeff k-d k) ≤ γ := by
      have hx := coefficient P.coeff Q.coeff n m k
      rw [rebuild P n hd,rebuild Q m hf] at hx
      rw [hx,show conv P.coeff Q.coeff n m k-d k =
        (conv P.coeff Q.coeff n m k-conv a b n m k)+(conv a b n m k-d k) by abel]
      exact (components_add ..).trans
        ((add_le_add (propagated k hα hβ ha hb) (hr k hk)).trans he)
    exact ⟨natDegree_mul_le.trans (Nat.add_le_add hd hf),
      (components_nonneg _).trans (err 0 (Nat.zero_le _)),err⟩

/-- The unscaled stored product contributes only through the local
coefficient centers, the reported component radius, and the exact
input leading coefficient. -/
lemma compare_one (v : Product n P c E) (a : ℂ[X]) (k : ℕ) (hk : k ≤ n) :
    ‖(C (a.coeff n)*P-a).coeff k‖ ≤
      ‖a.coeff n * c k - a.coeff k‖ + components (a.coeff n)*E := by
  have h := v.bounds.2.2 k hk
  have hn (z : ℂ) : ‖z‖ ≤ components z := Complex.norm_le_abs_re_add_abs_im _
  rw [coeff_sub,coeff_C_mul,show a.coeff n*P.coeff k-a.coeff k =
      (a.coeff n*c k-a.coeff k)+a.coeff n*(P.coeff k-c k) by ring]
  refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
  rw [norm_mul]
  exact mul_le_mul (hn _) ((hn _).trans h) (norm_nonneg _) (components_nonneg _)

/-- Both targets on the same polynomial. The numerator comparison
is squared here to match integer arithmetic at the root node. -/
theorem accepted (v : Product n P c E) (a : ℂ[X]) (g : ℕ → ℝ)
    {δ : ℝ} (ht : 0 ≤ δ) (d : ℕ → ℝ)
    (hd : ∀ j ≤ n, ‖a.coeff n*c j-a.coeff j‖ + components (a.coeff n)*E ≤ d j)
    (hN : ∑ j ∈ range (n+1), (d j)^2 ≤ δ^2 * ∑ j ∈ range (n+1), ‖a.coeff j‖^2)
    (hE : ∀ j ≤ n, d j ≤ δ * Real.exp (g j)) :
    Near n g a (C (a.coeff n)*P) δ := by
  have h (j : ℕ) (hj : j ≤ n) := (compare_one v a j hj).trans (hd j hj)
  refine ⟨ht,?_,fun j hj => (h j hj).trans (hE j hj)⟩
  have hs : two n (C (a.coeff n)*P-a)^2 ≤ (δ * two n a)^2 := by
    rw [two_sq,mul_pow,two_sq]
    exact (Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _)
      (h j (Nat.le_of_lt_succ (mem_range.mp hj))) 2).trans hN
  nlinarith [mul_nonneg ht (two_nonneg n a)]

end
end CertifiedRoots.DyadicRecovery.Packed
