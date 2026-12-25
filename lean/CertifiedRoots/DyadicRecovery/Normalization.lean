import CertifiedRoots.DyadicRecovery.Convolution

/-!
# Entry into the exclusion test

For the distant case, a lower bound on coefficient mass ensures a
nonzero approximate constant. The actual subdivision precision then
covers normalization and one step of integer rounding.
-/

namespace CertifiedRoots.DyadicRecovery.Graeffe

open Finset Polynomial

def shiftBits (d D T G : ℕ) := G+T+18+(d+3)/4+16*D.size+64
def rowBits (d : ℕ) := (d+7)/8+16*d.size+64

noncomputable def charge (d : ℕ) : ℝ := (2*d+3)/2^rowBits d
noncomputable def delta (d D T G : ℕ) : ℝ := d*(D+1)*(2*d+4)/2^shiftBits d D T G

theorem small_charges {d D : ℕ} (hd : 1 ≤ d) (hD : d ≤ D) (T G : ℕ) :
    8*2^(G+(d+9)/10)*delta d D T G ≤ allowance d/2 ∧ charge d ≤ allowance d/2 := by
  obtain ⟨h0,h1⟩ := graeffe_initial (T := T) (G := G) hd hD
  have hs : (d:ℝ)*(D+1)*(2*d+4) * 2^((d+9)/10+3+G+(bits d+1)) ≤ 2^shiftBits d D T G := by
    unfold bits shiftBits
    exact_mod_cast h0
  have hr : (2*(d:ℝ)+3)*2^(bits d+1) ≤ 2^rowBits d := by
    unfold bits rowBits
    exact_mod_cast h1
  unfold delta allowance charge
  constructor
  · rw [pow_add, pow_add, pow_add (2:ℝ) ((d+9)/10), pow_succ (2:ℝ) (bits d)] at hs
    rw [pow_add]
    field_simp
    linarith
  · rw [pow_succ] at hr
    field_simp
    linarith

theorem far_lower (p : ℂ[X]) {d G : ℕ} (hp : p.natDegree ≤ d)
    (hm : 1/(2:ℝ)^G ≤ ∑ j ∈ range (d+1), ‖p.coeff j‖)
    (hfar : ∀ z : ℂ, p.eval z = 0 → 16 ≤ ‖z‖) :
    1/(2:ℝ)^(G+(d+9)/10) ≤ ‖p.coeff 0‖ := by
  have hpow : (1/2:ℝ)^((d+9)/10) ≤ (16/17:ℝ)^d := by
    calc
      _ ≤ ((16/17:ℝ)^10)^((d+9)/10) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ _ := by
        rw [← pow_mul]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc
    _ = (1/2:ℝ)^((d+9)/10)*(1/2^G) := by rw [pow_add, one_div_pow]; field_simp
    _ ≤ _ := (mul_le_mul hpow hm (by positivity) (by positivity)).trans (distant_constant p hp hfar)

/-- The shift error is small enough both to start the test and to
carry it through normalization. S is the positive dyadic multiplier
which puts a largest component in [1,2) before the initial floors. -/
theorem normalization (p : ℂ[X]) {d D G T : ℕ} (hd : 1 ≤ d) (hD : d ≤ D)
    (hp : p.natDegree ≤ d) (hm : 1/(2:ℝ)^G ≤ ∑ j ∈ range (d+1), ‖p.coeff j‖)
    (hfar : ∀ z : ℂ, p.eval z = 0 → 16 ≤ ‖z‖)
    (w : ℂ) (he : ‖w-p.coeff 0‖ ≤ delta d D T G) :
    w ≠ 0 ∧ ∀ S : ℝ, 0 < S → S*max |w.re| |w.im| ≤ 2 →
      S*delta d D T G + charge d ≤ allowance d := by
  let U := (2:ℝ)^(G+(d+9)/10)
  obtain ⟨hs,hr⟩ := small_charges hd hD T G
  have hu : 0 < U := by unfold U; positivity
  have hf : 1/U ≤ ‖p.coeff 0‖ := far_lower p hp hm hfar
  have ha : allowance d ≤ 1 := by
    unfold allowance
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hδ : delta d D T G ≤ (1/U)/2 := by
    rw [div_right_comm, le_div_iff₀ hu]
    change 8*U*delta d D T G ≤ allowance d/2 at hs
    linarith
  have ht := norm_sub_le w (w-p.coeff 0)
  rw [sub_sub_cancel] at ht
  have hm' : 1/U ≤ 2*‖w‖ := by linarith
  have hp' : 0 < ‖w‖ := by linarith [show 0 < 1/U by positivity]
  refine ⟨norm_pos_iff.mp hp', ?_⟩
  intro S hS hmax
  have hS' : S ≤ 8*U := by
    rw [← div_le_iff₀ hu, div_eq_mul_one_div]
    linarith [mul_le_mul_of_nonneg_left (components_peak w) hS.le,
      mul_le_mul_of_nonneg_left hm' hS.le]
  have hb := mul_le_mul_of_nonneg_right hS' (by unfold delta; positivity : 0 ≤ delta d D T G)
  change 8*U*delta d D T G ≤ allowance d/2 at hs
  linarith

end CertifiedRoots.DyadicRecovery.Graeffe
