import CertifiedRoots.DyadicRecovery.Protection

/-!
# Clear disks after accumulating the charges for successive probes

The retained degrees strictly decrease. Earlier truncations are
indexed by their retained degree q and charged to the same current
polynomial, even when their centers and source masses differed.
-/

namespace CertifiedRoots.DyadicRecovery.ClearDisk

open Metric Finset Polynomial
noncomputable section

lemma geometric (s : Finset ℕ) (h : ∀ q ∈ s, 2 ≤ q) :
    ∑ q ∈ s, 1/(2:ℝ)^q ≤ 1/2 := by
  let m := s.sup id+2
  have hs : s ⊆ range m \ range 2 := by
    intro q hq
    have hu : q ≤ s.sup id := le_sup (f:=id) hq
    exact mem_sdiff.mpr ⟨mem_range.mpr (by unfold m; omega),
      fun hv => (h q hq).not_gt (mem_range.mp hv)⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
  have hm : range 2 ⊆ range m := range_mono (by unfold m; omega)
  have ht := sum_sdiff hm (f:=fun q => 1/(2:ℝ)^q)
  have h₂ : ∑ q ∈ range 2, 1/(2:ℝ)^q = 3/2 := by norm_num [sum_range_succ]
  have hb : ∑ q ∈ range m, 1/(2:ℝ)^q ≤ 2 := by
    have hv := geom_sum_mul (1/2:ℝ) m
    simp only [div_pow,one_pow] at hv
    linarith [show 0 ≤ 1/(2:ℝ)^m by positivity]
  linarith

/-- Each earlier shortened degree provides a (possibly different)
upper estimate on radius 20 and a lower estimate on the current mass. -/
def Term (p : ℂ[X]) (d q : ℕ) (t : ℝ) : Prop :=
  ∃ (A H K : ℕ) (S : ℝ), 0 < S ∧
    (∀ z ∈ ball (0:ℂ) 20, ‖p.eval z‖ < 2^(A+1)*S) ∧
    S/2^(H+1) ≤ Shift.circle d (1/64) p.coeff ∧
    1536 ≤ q ∧ 32*(A+4) ≤ q ∧ 32*H ≤ q ∧ 32*K ≤ q ∧
    t ≤ S*2^(A+K)/2^(2*q)

variable {p v : ℂ[X]} {d : ℕ} {e : ℝ} {x : ℂ}

lemma estimate (hp : p.natDegree ≤ d) (hz : ∀ z ∈ ball (0:ℂ) 20, p.eval z ≠ 0)
    (hx : ‖x‖ ≤ 16) (s : Finset ℕ) (t : ℕ → ℝ) (hh : ∀ q ∈ s, Term p d q (t q))
    (he : e ≤ Shift.circle d 1 p.coeff / 2^(3*d+4) + ∑ q ∈ s, t q) :
    e < ‖p.eval x‖ := by
  have hpos := norm_pos_iff.mpr (hz x (mem_ball_zero_iff.mpr (by linarith)))
  have hl : ∀ q ∈ s, 2 ≤ q := by
    intro q hq
    obtain ⟨_,_,_,_,_,_,_,ha,_⟩ := hh q hq
    omega
  have hs : ∑ q ∈ s, t q ≤ ‖p.eval x‖*(1/2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (geometric s hl) hpos.le)
    rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨_,_,_,_,hS,hu,hm,h₁,h₂,h₃,h₄,ht⟩ := hh q hq
    rw [← mul_div_assoc,mul_one]
    exact ht.trans (charge hp hS hz hu hm hx h₁ h₂ h₃ h₄)
  have hn : Shift.circle d 1 p.coeff / 2^(3*d+4) ≤ 3/32*‖p.eval x‖ := by
    have hu := floor_protection hp hz hx
    rw [div_pow,one_pow,show (8:ℝ) = 2^3 by norm_num,← pow_mul] at hu
    rw [pow_add]
    rw [show Shift.circle d 1 p.coeff / (2^(3*d)*2^4) =
      (1/2^(3*d) * Shift.circle d 1 p.coeff) / 16 by ring]
    linarith
  linarith

lemma error (x : ℂ) (hp : p.natDegree ≤ d) (hv : v.natDegree ≤ d)
    (hx : ‖x‖ ≤ 16) :
    ‖p.eval x-v.eval x‖ ≤ Shift.circle d 32 (fun i => p.coeff i-v.coeff i) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp),eval_eq_sum_range' (Nat.lt_succ_of_le hv),
    ← sum_sub_distrib]
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
  rw [← sub_mul,norm_mul,norm_pow]
  exact mul_le_mul (Complex.norm_le_abs_re_add_abs_im _)
    (pow_le_pow_left₀ (norm_nonneg _) (show ‖x‖ ≤ 32 by linarith) _)
    (by positivity) (components_nonneg _)

/-- A nominal row remains clear for the Graeffe test even if it
has many fewer coefficients than the true polynomial. -/
theorem preserved (hp : p.natDegree ≤ d) (hv : v.natDegree ≤ d)
    (hz : ∀ z ∈ ball (0:ℂ) 20, p.eval z ≠ 0)
    (s : Finset ℕ) (t : ℕ → ℝ) (hh : ∀ q ∈ s, Term p d q (t q))
    (he : Shift.circle d 32 (fun i => p.coeff i-v.coeff i) ≤
      Shift.circle d 1 p.coeff / 2^(3*d+4) + ∑ q ∈ s, t q) :
    ∀ x : ℂ, v.eval x = 0 → 16 < ‖x‖ := by
  intro x hx
  by_contra! hw
  have hf := (error x hp hv hw).trans_lt (estimate hp hz hw _ _ hh he)
  rw [hx,sub_zero] at hf
  exact hf.false

end
end CertifiedRoots.DyadicRecovery.ClearDisk
