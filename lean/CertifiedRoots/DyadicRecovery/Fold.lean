import CertifiedRoots.DyadicRecovery.Convert

/-!
# Error before the angular transform

A positive radial step updates a coordinate from that coordinate and
the preceding lower order. Truncation at d never affects the retained
orders. Use absolute errors per coordinate. After folding, divide each
bucket once by the original Gaussian integer endpoint. This proof
allows a floor charge even on terms where the program is exact.
-/

namespace CertifiedRoots.DyadicRecovery.Fold

open Finset Conversion
noncomputable section

variable {r μ v G c : ℝ} {n d k j s τ T m : ℕ}

lemma row_bound (f : ℕ → ℕ → ℝ) (hr : 0 ≤ r) (hμ : 0 ≤ μ)
    (hG : 1 ≤ G) (hR : r+μ ≤ G) (hv : 0 ≤ v) (hc : 0 ≤ c)
    (h₀ : ∀ j ≤ d, f 0 j ≤ c)
    (hstep : ∀ k < n, ∀ j ≤ d, f (k+1) j ≤ r*f k j+μ*f k (j-1)+v)
    (hk : k ≤ n) (hj : j ≤ d) : f k j ≤ (c+k*v)*G^k := by
  induction k generalizing j with
  | zero => simpa using h₀ j hj
  | succ k ih =>
    have ha : 0 ≤ G := by linarith
    have hb : v ≤ v*G^(k+1) := le_mul_of_one_le_right hv (one_le_pow₀ hG)
    calc
      _ ≤ r*f k j+μ*f k (j-1)+v := hstep k hk j hj
      _ ≤ (r+μ)*((c+k*v)*G^k)+v*G^(k+1) := by
        rw [add_mul]
        exact add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (ih (by omega) hj) hr)
          (mul_le_mul_of_nonneg_left (ih (by omega) (by omega)) hμ)) hb
      _ ≤ G*((c+k*v)*G^k)+v*G^(k+1) := by gcongr
      _ = _ := by rw [pow_succ]; push_cast; ring

def step (r μ : ℝ) (u : ℕ → ℝ) (j : ℕ) :=
  r*u j+μ*(if j=0 then 0 else u (j-1))

lemma combine (u w : ℕ → ℝ) (hr : 0 ≤ r) (hμ : 0 ≤ μ) (j : ℕ) :
    |step r μ u j-step r μ w j| ≤ r*|u j-w j|+μ*|u (j-1)-w (j-1)| := by
  unfold step
  split
  · rw [mul_zero,add_zero,add_zero,← mul_sub,abs_mul,abs_of_nonneg hr]
    exact le_add_of_nonneg_right (by positivity)
  · rw [add_sub_add_comm,← mul_sub,← mul_sub]
    simpa only [abs_mul,abs_of_nonneg hr,abs_of_nonneg hμ] using
      (abs_add_le (r*(u j-w j)) (μ*(u (j-1)-w (j-1))))

theorem radial (exactRow rounded : ℕ → ℕ → ℝ) (hr : 0 ≤ r) (hμ : 0 ≤ μ)
    (hG : 1 ≤ G) (hR : r+μ ≤ G) (hv : 0 < v)
    (hg : G^n ≤ 2^s) (ht : n < 2^T)
    (h₀ : ∀ j ≤ d, rounded 0 j = exactRow 0 j)
    (h₁ : ∀ k < n, ∀ j ≤ d, exactRow (k+1) j = step r μ (exactRow k) j)
    (h₂ : ∀ k < n, ∀ j ≤ d,
      rounded (k+1) j = v*⌊step r μ (rounded k) j/v⌋)
    (hk : k ≤ n) (hj : j ≤ d) :
    |rounded k j-exactRow k j| ≤ 2^(T+s)*v := by
  let e (k j : ℕ) := |rounded k j-exactRow k j|
  have start : ∀ j ≤ d, e 0 j ≤ 0 := by
    intro j hj
    simp [e,h₀ j hj]
  have hstep (k : ℕ) (hk : k < n) (j : ℕ) (hj : j ≤ d) :
      e (k+1) j ≤ r*e k j+μ*e k (j-1)+v := by
    have hf (x : ℝ) : |v*⌊x/v⌋-x| ≤ v := by
      have ha := (le_div_iff₀ hv).mp (Int.floor_le (x/v))
      have hb := (div_lt_iff₀ hv).mp (Int.lt_floor_add_one (x/v))
      rw [abs_le]
      constructor <;> linarith
    unfold e
    rw [h₂ k hk j hj,h₁ k hk j hj,add_comm _ v]
    exact (abs_sub_le _ (step r μ (rounded k) j) _).trans
      (add_le_add (hf _) (combine _ _ hr hμ _))
  have h := row_bound e hr hμ hG hR hv.le le_rfl start hstep hk hj
  have he : (k:ℝ) ≤ 2^T := by exact_mod_cast hk.trans ht.le
  have hp := (pow_le_pow_right₀ hG hk).trans hg
  refine h.trans ?_
  rw [zero_add,mul_right_comm,pow_add]
  have := le_trans zero_le_one hG
  gcongr

def folded (a : ℕ → ℂ) (bucket : ℕ → Fin m) (n : ℕ) (i : Fin m) :=
  ∑ k ∈ (range (n+1)).filter (fun k => bucket k = i), a k

lemma weight_bound (a : ℕ → ℂ) (bucket : ℕ → Fin m) (hn : n < 2^T)
    (ha : ∀ k ≤ n, ‖a k‖ ≤ 2^(τ+s)) :
    (∑ i, ‖folded a bucket n i‖) ≤ 2^(τ+T+s) := by
  unfold folded
  refine (sum_le_sum fun i _ => norm_sum_le _ _).trans ?_
  rw [sum_fiberwise (range (n+1)) bucket (fun i => ‖a i‖)]
  refine (sum_le_sum (fun i hi => ha i (Nat.le_of_lt_succ (mem_range.mp hi)))).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,show τ+T+s = T+(τ+s) by omega,pow_add (2:ℝ) T (τ+s)]
  have hc : n+1 ≤ 2^T := hn
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc : (↑(n+1):ℝ) ≤ 2^T) (by positivity)

lemma one_term (a den raw : ℂ) (u w : ℝ) (hden : 1 ≤ ‖den‖)
    (ha : ‖a‖ ≤ 2^τ)
    (hw : |w-u| ≤ 2^(T+s)*v)
    (hraw : ‖raw-a*den*w‖ ≤ 2*v) :
    ‖raw/den-a*u‖ ≤ 2*v+2^τ*(2^(T+s)*v) := by
  have hn := norm_pos_iff.mp (show 0 < ‖den‖ by linarith)
  rw [show raw/den-a*u = (raw-a*den*w)/den+a*((w-u:ℝ):ℂ) by
    push_cast; field_simp;ring]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_div]
    exact (div_le_self (norm_nonneg _) hden).trans hraw
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul ha hw (abs_nonneg _) (by positivity)

/-- The pre-FFT bound in the integer restart, valid for either radix
schedule and a possible changed highest coefficient. -/
theorem bucket_error (a raw : ℕ → ℂ) (bucket : ℕ → Fin m) (i : Fin m)
    (u w : ℕ → ℝ) (den : ℂ) (hden : 1 ≤ ‖den‖) (hv : 0 < v) (hn : n < 2^T)
    (ha : ∀ k ≤ n, ‖a k‖ ≤ 2^τ)
    (hw : ∀ k ≤ n, |w k-u k| ≤ 2^(T+s)*v)
    (hraw : ∀ k ≤ n, ‖raw k-a k*den*w k‖ ≤ 2*v) :
    ‖down v (folded raw bucket n i/den)-folded (fun k => a k*u k) bucket n i‖ ≤
      2^(τ+3*T+s+3)*v := by
  have hb : ‖folded raw bucket n i/den-folded (fun k => a k*u k) bucket n i‖ ≤
      (2:ℝ)^T*(2*v+2^τ*(2^(T+s)*v)) := by
    unfold folded
    rw [Finset.sum_div,← sum_sub_distrib]
    refine (norm_sum_le ..).trans ?_
    refine (sum_le_sum (g:=fun _ => 2*v+2^τ*(2^(T+s)*v)) (fun k hk => ?_)).trans ?_
    · have hk' := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1)
      exact one_term _ _ _ _ _ hden (ha k hk') (hw k hk') (hraw k hk')
    · rw [sum_const,nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (card_filter_le _ _).trans ((card_range _).le.trans hn)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (folded raw bucket n i/den) _).trans
    ((add_le_add (floor_error hv _) hb).trans ?_)
  have ha₁ : 1 ≤ (2:ℝ)^(τ+2*T+s) := one_le_pow₀ (by norm_num)
  have ha₂ : (2:ℝ)^T ≤ 2^(τ+2*T+s) := pow_le_pow_right₀ (by norm_num) (by omega)
  have ha₃ : (2:ℝ)^(τ+2*T+s) ≤ 2^(τ+3*T+s) := pow_le_pow_right₀ (by norm_num) (by omega)
  have he : (2:ℝ)^T * (2^τ * (2^(T+s)*v)) = 2^(τ+2*T+s)*v := by
    rw [show 2*T = T+T by omega]
    simp only [pow_add]
    ring
  rw [mul_add,he,pow_add _ (τ+3*T+s) 3]
  linarith [mul_le_mul_of_nonneg_right ha₁ hv.le,
    mul_le_mul_of_nonneg_right ha₂ hv.le,mul_le_mul_of_nonneg_right ha₃ hv.le]

end
end CertifiedRoots.DyadicRecovery.Fold
