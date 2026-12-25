import CertifiedRoots.DyadicRecovery.ScaledRows

/-!
# Sums of the largest coefficient errors at every variable scale

The threshold form compares any subset of error entries with the
partial sum of the same number of largest input entries. The threshold
may be chosen at either side of a tie. The final theorem includes the
initial endpoint perturbation and the exact power-of-two budget.
-/

namespace CertifiedRoots.DyadicRecovery.Rows

open Polynomial FastStage2 Finset

noncomputable section

variable {n : ℕ} {R η δ : ℝ} {p q : ℂ[X]}

/-- The sum of the positive parts above c plus k copies of c. -/
def cap (n k : ℕ) (R : ℝ) (p : ℂ[X]) (c : ℝ) : ℝ :=
  k*c + ∑ j ∈ range (n+1), max (wt R p j-c) 0

theorem cap_exact {T : Finset ℕ} (ht : T ⊆ range (n+1)) {c : ℝ}
    (high : ∀ j ∈ T, c ≤ wt R p j)
    (low : ∀ j ∈ range (n+1), j ∉ T → wt R p j ≤ c) :
    cap n T.card R p c = ∑ j ∈ T, wt R p j := by
  unfold cap
  rw [← sum_subset ht (fun i hi hn => max_eq_right (sub_nonpos.mpr (low i hi hn)))]
  have h : ∑ j ∈ T, max (wt R p j-c) 0 = ∑ j ∈ T, (wt R p j-c) :=
    sum_congr rfl fun i hi => max_eq_left (sub_nonneg.mpr (high i hi))
  rw [h,sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

theorem cap_bound {S : Finset ℕ} (hs : S ⊆ range (n+1)) (c : ℝ) :
    ∑ j ∈ S, wt R p j ≤ cap n S.card R p c := by
  calc
    _ ≤ ∑ j ∈ S, (c + max (wt R p j-c) 0) := by
      refine sum_le_sum fun i _ => ?_
      linarith [le_max_left (wt R p i-c) (0:ℝ)]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      exact add_le_add (le_refl _) (sum_le_sum_of_subset_of_nonneg hs
        fun _ _ _ => le_max_right _ _)

theorem mass_bound {S : Finset ℕ} (hs : S ⊆ range (n+1)) (c : ℝ) :
    S.card * mass n R p ≤ ((n:ℝ)+1)*cap n S.card R p c := by
  have hk : (S.card : ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast
    (show S.card ≤ n+1 by simpa using card_le_card hs)
  have ht : 0 ≤ ∑ j ∈ range (n+1), max (wt R p j-c) 0 :=
    sum_nonneg fun _ _ => le_max_right _ _
  have h := cap_bound (R:=R) (p:=p) (Finset.Subset.refl (range (n+1))) c
  rw [card_range,cap,Nat.cast_add,Nat.cast_one] at h
  unfold mass cap
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) S.card),
    mul_le_mul_of_nonneg_right hk ht]

theorem Control.partial_sum (h : Control n R p q η δ) {S : Finset ℕ}
    (hs : S ⊆ range (n+1)) (c : ℝ) :
    ∑ j ∈ S, wt R (q-p) j ≤ δ * cap n S.card R p c := by
  have hp : 0 < (n:ℝ)+1 := by positivity
  have ha := sum_le_sum (s:=S) (fun j hj => h.rows j (Nat.le_of_lt_succ (mem_range.mp (hs hj))))
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at ha
  have hb := mul_le_mul_of_nonneg_left (cap_bound (R:=R) (p:=p) hs c)
    (mul_nonneg hp.le h.eta)
  have hd := mul_le_mul_of_nonneg_left (mass_bound (R:=R) (p:=p) hs c) (sub_nonneg.mpr h.order)
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith

theorem Control.top (h : Control n R p q η δ) {S T : Finset ℕ}
    (hs : S ⊆ range (n+1)) (ht : T ⊆ range (n+1)) (he : S.card = T.card) {c : ℝ}
    (high : ∀ j ∈ T, c ≤ wt R p j)
    (low : ∀ j ∈ range (n+1), j ∉ T → wt R p j ≤ c) :
    ∑ j ∈ S, wt R (q-p) j ≤ δ * ∑ j ∈ T, wt R p j := by
  have hb := h.partial_sum hs c
  rw [he,cap_exact ht high low] at hb
  exact hb

theorem Control.mono (h : Control n R p q η δ) (hR : 0 < R) {ε : ℝ} (he : δ ≤ ε) :
    Control n R p q η ε := by
  have hp : 0 ≤ mass n R p := sum_nonneg fun i _ => pos hR p i
  exact ⟨h.eta,h.order.trans he,fun j hj => (h.rows j hj).trans
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (by linarith) hp))⟩

/-- Simultaneous, including all positive radii. The k=n+1 case is the
scaled coefficient 1-norm. The k=1 case is the scaled maximum norm. -/
theorem uniform {b B T : ℕ} (hn : 0 < n) (ht : n < 2^T)
    (hB : b+2*T+2 ≤ B) (p : ℂ[X]) (r u : Fin n → ℂ)
    (hd : ∀ i, ‖u i-r i‖ ≤ (1/(2:ℝ)^B)*‖r i‖)
    (t : ℕ → ℝ) (ht0 : ∀ k ≤ n, 0 ≤ t k) (ht1 : ∀ k ≤ n, t k ≤ 1/(2:ℝ)^(b+3))
    (hfactor : ∀ k ≤ n, (prodPoly (p.coeff n) r).coeff k =
      (((1+t k)/(1+t n) : ℝ) : ℂ) * p.coeff k) {R : ℝ} (hR : 0 < R) :
    Control n R p (prodPoly (p.coeff n) u) (1/(2:ℝ)^(b+3)) (1/(2:ℝ)^b) := by
  have hq : Control n R p (prodPoly (p.coeff n) r) (1/(2:ℝ)^(b+3)) (1/(2:ℝ)^(b+3)) := by
    refine ⟨by positivity,le_rfl,fun k hk => ?_⟩
    unfold wt
    rw [sub_self,zero_mul,add_zero,coeff_sub,hfactor k hk]
    have he := endpoint_change (p.coeff k) (ht0 k hk) (ht1 k hk) (ht0 n le_rfl) (ht1 n le_rfl)
    rw [mul_assoc ((n:ℝ)+1) _ (‖p.coeff k‖*R^k), ← mul_assoc (1/(2:ℝ)^(b+3)) _ (R^k)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity)
  have h := replace hn hR (p.coeff n) r u (by positivity) hd hq univ
  simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin] at h
  have hnt : (n:ℝ)+1 ≤ 2^T := by exact_mod_cast Nat.succ_le_of_lt ht
  have hc : (((n:ℝ)+1)^2) * (1/(2:ℝ)^B) ≤ (1/(2:ℝ)^b)/4 := by
    have hpow : (2:ℝ)^(b+2*T+2) ≤ 2^B := pow_le_pow_right₀ (by norm_num) hB
    rw [pow_add,pow_add,mul_comm 2 T,pow_mul] at hpow
    calc
      _ ≤ ((2:ℝ)^T)^2 * (1/(2:ℝ)^B) := by gcongr
      _ ≤ _ := by field_simp; linarith
  apply h.mono hR
  calc
    _ ≤ (1+1/(2:ℝ)^(b+3))*(1+↑(n+1 : ℕ)*(1/(2:ℝ)^B))^(n+1)-1 := by
      rw [Nat.cast_add,Nat.cast_one]
      gcongr
      all_goals first | omega | exact le_add_of_nonneg_right (by positivity)
    _ ≤ _ := by
      apply le_of_lt
      apply whole_list (n+1) (by positivity)
      · rw [div_le_one (by positivity)]
        exact one_le_pow₀ (by norm_num)
      · positivity
      · positivity
      · rw [pow_add]; field_simp; norm_num
      · simpa using hc

end
end CertifiedRoots.DyadicRecovery.Rows
