import CertifiedRoots.DyadicRecovery.ClearDisk
import CertifiedRoots.DyadicRecovery.Probe
import CertifiedRoots.DyadicRecovery.Fourier
import CertifiedRoots.DyadicRecovery.Mass

/-!
# Finite estimates for shortened rows on the clearance disk

Use a finite Fourier average to locate a witness for the small-radius
coefficient mass. Turn the log-potential estimate into an absolute
lower bound on the polynomial throughout the radius-16 disk.
-/

namespace CertifiedRoots.DyadicRecovery.ClearDisk

open Polynomial Finset Metric
noncomputable section

variable {p : ℂ[X]} {d A H : ℕ} {x : ℂ} {S : ℝ}

lemma witness (hp : p.natDegree ≤ d) {M : ℝ} (hM : 0 < M)
    (hm : 4*M ≤ Shift.circle d (1/64) p.coeff) :
    ∃ y : ℂ, ‖y‖ = 1 ∧ M ≤ ‖p.eval y‖ := by
  by_contra! hex
  let n := d+1
  have hn : 0 < n := by unfold n; omega
  let ω := Complex.exp (2*Real.pi*Complex.I/n)
  have hω : IsPrimitiveRoot ω n := Complex.isPrimitiveRoot_exp n hn.ne'
  have h : ∀ t < n, ‖Fourier.grid n ω p.coeff t‖ ≤ M := by
    intro t _
    rw [Fourier.eval_grid p (Nat.lt_succ_of_le hp)]
    exact (hex (ω^t) (by rw [norm_pow,hω.norm'_eq_one hn.ne',one_pow])).le
  have hh : ∀ k < n, ‖p.coeff k‖ ≤ M := by
    intro k hk
    have hv := (Fourier.grid_bounds hn hω _ (fun _ => M) h).1 k hk
    rw [sum_const,card_range,nsmul_eq_mul] at hv
    exact le_of_mul_le_mul_left hv (by positivity : (0:ℝ) < n)
  have hs : Shift.circle d (1/64) p.coeff ≤ 3*M := by
    calc
      _ ≤ ∑ k ∈ range n, 3/2*M*(1/64)^k := by
        unfold Shift.circle Shift.mass
        refine sum_le_sum fun k hk => ?_
        exact mul_le_mul_of_nonneg_right ((components_bound _).trans (by
          gcongr
          exact hh k (mem_range.mp hk))) (by positivity)
      _ ≤ _ := by
        rw [← mul_sum]
        have hv : (∑ k ∈ range n, (1/64:ℝ)^k) ≤ 2 := by
          linarith [geom_sum_mul (1/64:ℝ) n,show 0 ≤ (1/64:ℝ)^n by positivity]
        exact (mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ) ≤ 3/2*M)).trans_eq
          (by ring)
  linarith

theorem protected_disk (hp : p.natDegree ≤ d) (hS : 0 < S)
    (hz : ∀ z ∈ ball (0:ℂ) 20, p.eval z ≠ 0)
    (hu : ∀ z ∈ ball (0:ℂ) 20, ‖p.eval z‖ < 2^(A+1)*S)
    (hm : S/2^(H+1) ≤ Shift.circle d (1/64) p.coeff)
    (hx : ‖x‖ ≤ 16) :
    S/2^(10*(A+H+4)) ≤ ‖p.eval x‖ := by
  have hm' : 4*(S/2^(H+3)) ≤ Shift.circle d (1/64) p.coeff := by
    refine Eq.trans_le ?_ hm
    rw [show H+3 = H+1+2 by omega,pow_add (2:ℝ) (H+1)]
    ring
  obtain ⟨y,hy,hw⟩ := witness hp (M:=S/2^(H+3)) (by positivity) hm'
  have h₁ := protect p (B:=Real.log (2^(A+1)*S)) hz
    (fun z h => Real.log_lt_log (norm_pos_iff.mpr (hz z h)) (hu z h)) hx hy.le
  have h₂ := Real.log_le_log (by positivity) hw
  have h₃ : 0 < ‖p.eval x‖ := norm_pos_iff.mpr (hz x (mem_ball_zero_iff.mpr (by linarith)))
  rw [← Real.log_le_log_iff (by positivity) h₃]
  rw [Real.log_mul (by positivity) hS.ne',Real.log_pow] at h₁
  rw [Real.log_div hS.ne' (by positivity),Real.log_pow] at h₂ ⊢
  push_cast at h₁ h₂ ⊢
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith [show 0 ≤ (A:ℝ)*Real.log 2 by positivity]

/-- The absolute part of the error does not need information
from any earlier clipping. The ratio 1/8 is less than 4/21. -/
lemma floor_protection (hp : p.natDegree ≤ d)
    (hz : ∀ z ∈ ball (0:ℂ) 20, p.eval z ≠ 0) (hx : ‖x‖ ≤ 16) :
    (1/8:ℝ)^d * Shift.circle d 1 p.coeff ≤ 3/2*‖p.eval x‖ := by
  have hu : (1/8:ℝ)^d * mass d 1 p ≤ ‖p.eval x‖ := by
    apply mass_bound p hp x (by norm_num) (by norm_num) (by norm_num)
    intro z h
    have ht : 20 ≤ ‖z‖ := le_of_not_gt fun h' => hz z (mem_ball_zero_iff.mpr h') h
    have hh := norm_sub_norm_le z x
    rw [norm_sub_rev] at hh
    linarith
  have hb : Shift.circle d 1 p.coeff ≤ 3/2*mass d 1 p := by
    unfold Shift.circle Shift.mass mass
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    simpa only [one_pow,mul_one] using components_bound (p.coeff i)
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans (by linarith)

theorem charge {q K : ℕ} (hp : p.natDegree ≤ d) (hS : 0 < S)
    (hz : ∀ z ∈ ball (0:ℂ) 20, p.eval z ≠ 0)
    (hu : ∀ z ∈ ball (0:ℂ) 20, ‖p.eval z‖ < 2^(A+1)*S)
    (hm : S/2^(H+1) ≤ Shift.circle d (1/64) p.coeff)
    (hx : ‖x‖ ≤ 16) (hq : 1536 ≤ q)
    (ha : 32*(A+4) ≤ q) (hh : 32*H ≤ q) (hk : 32*K ≤ q) :
    S*2^(A+K)/2^(2*q) ≤ ‖p.eval x‖/2^q := by
  have hp' := protected_disk hp hS hz hu hm hx
  refine le_trans ?_ (div_le_div_of_nonneg_right hp' (by positivity))
  have h₂ := (tail_exponents hq ha hh hk).1
  have hh' : S/2^(10*(A+H+4))/2^q = S / (2^(10*(A+H+4))*2^q) := by ring
  rw [hh',div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,
    ← pow_add,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hS.le

end
end CertifiedRoots.DyadicRecovery.ClearDisk
