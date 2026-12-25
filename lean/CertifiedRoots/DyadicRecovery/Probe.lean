import CertifiedRoots.DyadicRecovery.Clip

/-!
# Certifying a probe and its descendants

The computed growth score enters as an upper bound on the sum
of the clipped component masses. The stored row can include zeros.
Every inequality before picking a descendant uses the original row.
-/

namespace CertifiedRoots.DyadicRecovery.Shift

open Finset
noncomputable section
variable {d k i q A h j u : ℕ} {a v : ℕ → ℂ} {e S : ℝ}

lemma initial_score (Z S : ℕ) (hS : 0 < S) :
    Z ≤ 2^(1+(Z.size-S.size))*S := by
  have hs : 0 < S.size := Nat.lt_size.mpr (by simp; omega)
  have hp : 2^(S.size-1) ≤ S := Nat.lt_size.mp (by omega)
  refine (Nat.lt_size_self Z).le.trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_left _ hp)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma small_start {H : ℕ} (hk : k+2 ≤ 2^h) (hh : H+h+2 ≤ q)
    (he : 0 ≤ e) (ha : e*2^q ≤ S+e) :
    (k+2:ℝ)*e ≤ S/2^(H+1) := by
  have ht : (k+2:ℝ) ≤ 2^h := by exact_mod_cast hk
  have hu : (k+2:ℝ)*2^(H+1)+1 ≤ 2^q := by
    have hm : 1 ≤ (2:ℝ)^(h+(H+1)) := one_le_pow₀ (by norm_num)
    calc
      _ ≤ 2^h * (2:ℝ)^(H+1)+1 := by gcongr
      _ ≤ 2^(h+(H+1)+1) := by rw [← pow_add,pow_succ]; linarith
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [le_div_iff₀ (by positivity)]
  linarith only [ha,mul_le_mul_of_nonneg_left hu he]

lemma set_degree (hA : 1 ≤ A) (hh : 2 ≤ h) (u : ℕ) :
    (u+8)*(A+4)+h+2 ≤ 32*(u+8)*(A+4+h) := by
  nlinarith

theorem probe (ap : Approx d k a v e) (hS : S = circle d 1 v)
    (hA : 1 ≤ A) (hg : circle d 128 (shrink v e) ≤ 2^A*S)
    (hk : k+2 ≤ 2^h) (hh : 2 ≤ h)
    (hq : q = 32*(u+8)*(A+4+h)) (ha : e*2^q ≤ S+e) :
    (∀ keep : ℕ, q ≤ keep →
      circle d 32 (fun i => (if i < keep then v i else 0)-a i) ≤
        (k+2:ℝ)*e + 2^A*S/4^q) ∧
    (∀ j : ℕ, j ≤ u → ∀ x : ℂ, components x ≤ 1 →
      S/2^((u+8)*(A+4)+1) ≤ circle d (1/2^(j+6)) (jet a d x 1) / 2^j) := by
  constructor
  · exact fun _ h₁ => (ap.shortened h₁).trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right hg (by positivity)))
  · have he := small_start hk (show (u+8)*(A+4)+h+2 ≤ q by rw [hq]; exact set_degree hA hh u)
        ap.pos ha
    have hs : 0 ≤ S := hS.symm ▸ circle_nonneg _ (by norm_num) _
    have hw : 2 ≤ (2:ℝ)^((u+8)*(A+4)+1) := le_self_pow₀ (by norm_num) (by omega)
    have hl : S/2 ≤ circle d 1 (shrink v e) := by
      linarith only [hS,ap.kept,he,div_le_div_of_nonneg_left hs (by norm_num) hw]
    intro j hj x hx
    exact descendant _ a _ hs hj hx hl hg (ap.distance.trans he)

/-- A floor plus one in place of a ceiling can only increase the
allowance for the discarded terms. -/
lemma allow_unit (q A S : ℕ) (h : A ≤ 2*q) :
    (2:ℝ)^A*S/4^q ≤ ((S/2^(2*q-A) : ℕ) : ℝ) + 1 := by
  rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,
    show (2:ℝ)^(2*q) = 2^A * 2^(2*q-A) by rw [← pow_add, Nat.add_sub_of_le h]]
  have hh : S < (S/2^(2*q-A)+1)*2^(2*q-A) := by
    have h₁ := Nat.mod_lt S (show 0 < 2^(2*q-A) by positivity)
    have h₂ := Nat.mod_add_div S (2^(2*q-A))
    rw [add_mul,one_mul,mul_comm (S/2^(2*q-A))]
    omega
  have h' : (S:ℝ) ≤ (((S/2^(2*q-A) : ℕ) : ℝ) + 1)*2^(2*q-A) := by exact_mod_cast hh.le
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ (2:ℝ)^A)).trans_eq (by ring)

end
end CertifiedRoots.DyadicRecovery.Shift
