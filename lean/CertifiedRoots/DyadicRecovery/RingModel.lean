import CertifiedRoots.DyadicRecovery.Binomial

/-!
# Uniform error of the recovered Taylor chart

A single allowance covers all three choices of the local degree. The
row of Taylor coefficients can be obtained from either angular transform.
Only the final per-coefficient error is required of the angular arithmetic.
-/

namespace CertifiedRoots.DyadicRecovery.Ring

open Finset Polynomial

variable {n K σ d G U s T : ℕ}

lemma adjusted {A B : ℕ} :
    1/(2:ℝ)^(A+B)*2^B = 1/2^A := by
  rw [pow_add]
  field_simp

lemma radial (a : ℕ → ℂ) (r z : ℂ) (hK : K ≤ n)
    (ha : (∑ i ∈ range (n+1), ‖a i‖) ≤ (2:ℝ)^U)
    (hi : K = n ∨ ((G+U+14)*σ ≤ K ∧
      ‖r‖ + 2/(3*(σ:ℝ)) ≤ 1-5/(6*(σ:ℝ)))) (hs : 0 < σ) (hz : ‖z‖ ≤ 2/3) :
    ‖(model a n).eval (r + ((1/σ:ℝ):ℂ)*z) -
      (model a K).eval (r + ((1/σ:ℝ):ℂ)*z)‖ ≤ 1/2^(G+14) := by
  rcases hi with h|⟨hm,hr⟩
  · rw [h,sub_self,norm_zero]; positivity
  let w := r+((1/σ:ℝ):ℂ)*z
  have hw : ‖w‖ ≤ 1-5/(6*(σ:ℝ)) := by
    refine (norm_add_le ..).trans (le_trans ?_ hr)
    rw [norm_mul,Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact add_le_add_right ((mul_le_mul_of_nonneg_left hz (by positivity :
      (0:ℝ) ≤ 1/σ)).trans_eq (by ring)) _
  rw [eval_model,eval_model]
  refine (majorant hK _ (fun i => ‖a i‖) (fun i => norm_nonneg _)
      (by positivity : (0:ℝ) ≤ 1/2^(G+14+U)) ?_).trans ?_
  · intro j _ hj
    have hi : (G+14+U)*σ ≤ j := by rw [show G+14+U = G+U+14 by omega]; omega
    have hf := contracted (i := j) (A := G+14+U) (σ := σ) (by positivity)
      ((norm_nonneg _).trans hw) (by exact_mod_cast hi)
    rw [norm_mul,norm_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) hw _).trans hf)
      (norm_nonneg _)
  · exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans_eq adjusted

lemma geometric_tail (a : ℕ → ℂ) (r z : ℂ) (hd : d ≤ K)
    (hb : 6*(G+12+(s+U)) ≤ 7*d)
    (hm : (∑ j ∈ range (K+1), ‖jet a K r (1/σ) j‖ * (3/2:ℝ)^j) ≤ 2^s*2^U)
    (hz : ‖z‖ ≤ 2/3) :
    ‖(∑ j ∈ range (K+1), jet a K r (1/σ) j*z^j) -
      ∑ j ∈ range (d+1), jet a K r (1/σ) j*z^j‖ ≤ 1/2^(G+12) := by
  rw [← pow_add] at hm
  refine (majorant hd _ (fun j => ‖jet a K r (1/σ) j‖*(3/2:ℝ)^j)
    (fun j => by positivity)
    (by positivity : (0:ℝ) ≤ 1/2^(G+12+(s+U))) ?_).trans ?_
  · intro j _ hj
    rw [norm_mul,norm_pow]
    have h : ‖z‖^j ≤ 1/2^(G+12+(s+U)) * (3/2:ℝ)^j := by
      calc
        _ ≤ (2/3:ℝ)^j := pow_le_pow_left₀ (norm_nonneg _) hz _
        _ = (4/9:ℝ)^j * (3/2:ℝ)^j := by rw [← mul_pow]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hj.le).trans (degree_ratio hb))
          (by positivity)
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq adjusted

/-- The exact disjunction used to stop selecting orders, including
the shorter model test with integer ceilings. -/
def Enough (K σ d G U s : ℕ) :=
  d = K ∨ 6*(G+12+(2*s+U)) ≤ 7*d ∨
    ∃ m ≤ d, raised K σ (G+14+U) (m+1) ≤ 1 ∧ 2*(2*(K-m)) ≤ 3*σ*(m+1)

lemma taylor (a : ℕ → ℂ) (r z : ℂ) (hK : K ≤ n) (hd : d ≤ K) (hs : 0 < σ)
    (hr : ‖r‖ ≤ 1) (hz : ‖z‖ ≤ 2/3)
    (ha : (∑ i ∈ range (n+1), ‖a i‖) ≤ (2:ℝ)^U)
    (growth : ∀ i ≤ K, (1/σ*(3/2:ℝ) + ‖r‖)^i ≤ 2^(2*s))
    (hen : Enough K σ d G U s) :
    ‖(model a K).eval (r + ((1/σ:ℝ):ℂ)*z) -
      ∑ j ∈ range (d+1), jet a K r (1/σ) j*z^j‖ ≤ 1/2^(G+12) := by
  rw [eval_model, ← eval_jet]
  rcases hen with h|h|⟨m,hm,ht,hstep⟩
  · rw [h,sub_self,norm_zero]; positivity
  · exact geometric_tail _ _ _ hd h
      (weighted_bound a r (by positivity) (by norm_num) hK ha growth) hz
  · have hmass : (∑ i ∈ range (K+1), ‖a i‖) ≤ (2:ℝ)^U :=
      (Finset.sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hK))
        (fun i _ _ => norm_nonneg _)).trans ha
    refine (omitted hd _ (fun j => (2:ℝ)^U*term K σ j) ?_).trans ?_
    · intro j _ _
      exact (short_term _ _ _ hr hz _).trans
        (mul_le_mul_of_nonneg_right hmass (term_nonneg _ _ _))
    · rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (short_mass hs hm hd ht hstep) (by positivity :
        (0:ℝ) ≤ 2^U)).trans ?_
      rw [pow_add _ (G+14) U,show G+14=G+12+2 by omega,pow_add _ (G+12) 2]
      field_simp
      norm_num

/-- Main chart theorem. U = τ+T. The transform errors include the
last floor to W = G+T+18 bits. -/
theorem uniform (a v : ℕ → ℂ) (r : ℂ) (hK : K ≤ n) (hd : d ≤ K)
    (hn : n < 2^T) (hs : 0 < σ) (hr : ‖r‖ ≤ 1)
    (ha : (∑ i ∈ range (n+1), ‖a i‖) ≤ (2:ℝ)^U)
    (hi : K = n ∨ ((G+U+14)*σ ≤ K ∧
      ‖r‖ + 2/(3*(σ:ℝ)) ≤ 1-5/(6*(σ:ℝ))))
    (growth : ∀ i ≤ K, (1/σ*(3/2:ℝ) + ‖r‖)^i ≤ 2^(2*s))
    (hen : Enough K σ d G U s)
    (hc : ∀ j ≤ d, ‖jet a K r (1/σ) j - v j‖ ≤ 4/2^(G+T+18))
    (z : ℂ) (hz : ‖z‖ ≤ 2/3) :
    ‖(model a n).eval (r + ((1/σ:ℝ):ℂ)*z) - (model v d).eval z‖ ≤ 1/2^G := by
  have he := prefix_error _ _ (hd.trans_lt (hK.trans_lt hn)) (by positivity)
    hc (show ‖z‖ ≤ 1 by linarith)
  have hu : 1/(2:ℝ)^(G+14)+1/2^(G+12)+2^T*(4/2^(G+T+18)) ≤ 1/2^G := by
    rw [pow_add _ G 14,pow_add _ G 12,pow_add _ (G+T) 18,pow_add _ G T]
    field_simp
    norm_num
  have h₁ := radial a r z hK ha hi hs hz
  have h₂ := taylor a r z hK hd hs hr hz ha growth hen
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)) he).trans hu)

end CertifiedRoots.DyadicRecovery.Ring
