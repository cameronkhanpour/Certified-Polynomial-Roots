import CertifiedRoots.DyadicRecovery.Angles

/-!
# Fixed-grid DFT precision for ordinary and grouped angular transforms

One step consumes f bits of the transform order. The recurrence allows
a chirp convolution with four approximated unit factors, even in steps
where a single binary butterfly is used. No bound on the number of
groups apart from their total order is needed.
-/

namespace CertifiedRoots.DyadicRecovery.Angles
noncomputable section

/-- Error contribution of a rounded product by a unit complex number. -/
lemma product_error {A B e δ : ℝ} {x y z w : ℂ}
    (ha : ‖x-z‖ ≤ e) (hb : ‖y-w‖ ≤ δ)
    (hz : ‖z‖ ≤ A) (hy : ‖y‖ ≤ B) :
    ‖x*y-z*w‖ ≤ e*B + A*δ := by
  rw [show x*y-z*w = (x-z)*y + z*(y-w) by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul ha hy (norm_nonneg _) ((norm_nonneg _).trans ha))
    (mul_le_mul hz hb (norm_nonneg _) ((norm_nonneg _).trans hz))

lemma butterfly {B E δ v : ℝ} {x y z w t u r : ℂ}
    (hx : ‖x-z‖ ≤ E) (hy : ‖y-w‖ ≤ E)
    (h : ‖z-w‖ ≤ B) (ht : ‖t-u‖ ≤ δ) (hu : ‖u‖ = 1)
    (hr : ‖r-(x-y)*t‖ ≤ 2*v) :
    ‖r-(z-w)*u‖ ≤ (2+2*δ)*E+B*δ+2*v := by
  have ha : ‖x-y-(z-w)‖ ≤ 2*E := by
    rw [show x-y-(z-w) = (x-z)-(y-w) by ring]
    exact (norm_sub_le ..).trans (by linarith)
  have hb : ‖t‖ ≤ 1+δ := by linarith [norm_sub_norm_le t u]
  have he := product_error ha ht h hb
  exact (norm_sub_le_norm_sub_add_norm_sub r ((x-y)*t) ((z-w)*u)).trans (by linarith)

/-- Stages of possibly different radices in the output-first order.
The top integer is log₂ of the product of the radices seen so far. -/
inductive Steps (v δ B E₀ : ℝ) : ℕ → ℝ → Prop where
  | start {e : ℝ} (h : e ≤ E₀) : Steps v δ B E₀ 0 e
  | group {e e' : ℝ} {a f : ℕ} (h : Steps v δ B E₀ a e) (hf : 1 ≤ f)
      (hs : e' ≤ 2^f*((1+5*δ)*e+(5*δ*B+10*v))) :
      Steps v δ B E₀ (a+f) e'

lemma accumulated {a : ℕ} {v δ B E₀ F e : ℝ} (h : Steps v δ B E₀ a e)
    (hd : 0 ≤ δ) (hd' : 5*δ ≤ 1/2) (hF : 0 ≤ F)
    (h₀ : E₀ ≤ F) (hs : 5*δ*B+10*v ≤ F/2) :
    e ≤ (2^a)^2 * F := by
  induction h with
  | start h => simpa using h.trans h₀
  | @group e e' a f h hf he ih =>
    have hp : (2:ℝ) ≤ 2^f := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hf
    have ht : F ≤ ((2:ℝ)^a)^2*F :=
      le_mul_of_one_le_left hF (one_le_pow₀ (one_le_pow₀ (by norm_num)))
    have hm : (1+5*δ)*e ≤ 3/2*((2^a)^2*F) :=
      (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 1+5*δ)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    apply he.trans
    rw [pow_add,show ((2:ℝ)^a*2^f)^2*F = 2^f*(2^f*((2^a)^2*F)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact le_trans (by linarith : _ ≤ 2*((2^a)^2*F))
      (mul_le_mul_of_nonneg_right hp (by positivity))

lemma dyadic_compare {r s : ℕ} (h : r ≤ s) : (2:ℝ)^r ≤ 2^s :=
  pow_le_pow_right₀ (by norm_num) h

/-- All group schedules meet the final allowance before the W-bit floor. -/
theorem angular_budget {a T τ S W : ℕ} (ha : a ≤ T+4)
    {v δ B E₀ e : ℝ} (hv : v = 1/2^(W+8*T+τ+S+48))
    (hδ : δ = 64*(a+1)*v) (hB : B = 2^(τ+T+S))
    (hE : E₀ = 2^(τ+3*T+S+3)*v)
    (h : Steps v δ B E₀ a e) :
    e ≤ 1/2^(W+4) := by
  let F := 2^(τ+3*T+S+15)*v
  have hv₀ : 0 ≤ v := by rw [hv]; positivity
  have hd : 0 ≤ δ := by rw [hδ]; positivity
  have hb : 0 ≤ B := by rw [hB]; positivity
  have ha' : (a:ℝ)+1 ≤ 2^a := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := a))
  have hs : 5*δ ≤ 2^(a+9)*v := by
    rw [hδ, pow_add]
    have hx := mul_le_mul_of_nonneg_right ha' hv₀
    norm_num
    linarith [mul_nonneg (show (0:ℝ) ≤ 2^a by positivity) hv₀]
  have hs' : 5*δ ≤ 1/2 := by
    apply hs.trans
    rw [hv,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    rw [← pow_succ]
    exact dyadic_compare (by omega)
  have h₀ : E₀ ≤ F := by
    rw [hE]
    exact mul_le_mul_of_nonneg_right (dyadic_compare (by omega)) hv₀
  have hadd : 5*δ*B+10*v ≤ F/2 := by
    have h₁ : 5*δ*B ≤ 2^(τ+3*T+S+13)*v := by
      apply (mul_le_mul_of_nonneg_right hs hb).trans
      rw [hB,mul_right_comm,← pow_add]
      exact mul_le_mul_of_nonneg_right (dyadic_compare (by omega)) hv₀
    have h₂ : 10*v ≤ 2^(τ+3*T+S+13)*v := by
      have hx : (10:ℝ) ≤ 2^4 := by norm_num
      exact mul_le_mul_of_nonneg_right (hx.trans (dyadic_compare (by omega))) hv₀
    unfold F
    rw [show τ+3*T+S+15 = τ+3*T+S+13+2 by omega,pow_add _ _ 2]
    linarith
  apply (accumulated h hd hs' (by unfold F; positivity) h₀ hadd).trans
  unfold F
  rw [← pow_mul,hv,← mul_assoc,← pow_add,← mul_div_assoc,mul_one,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact dyadic_compare (by omega)

lemma final_floor {W : ℕ} {x z r : ℂ}
    (h : ‖x-z‖ ≤ 1/2^(W+4)) (hf : ‖r-x‖ ≤ 2/2^W) :
    ‖r-z‖ ≤ 4/2^W := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ x _).trans ((add_le_add hf h).trans ?_)
  rw [pow_add]
  field_simp
  norm_num

end
end CertifiedRoots.DyadicRecovery.Angles
