import CertifiedRoots.DyadicRecovery.ProtectedSum

/-!
# Instantiate clearance terms from the actual stored row

There is a choice of scale outside the Taylor series. It is one for
the counting polynomial and 2^-j for its local derivative after j
levels of subdivision. Both estimates use the same clipped mass.
-/

namespace CertifiedRoots.DyadicRecovery.Shift

open Finset Polynomial Metric
noncomputable section

variable {d k q j u A h K : ℕ} {a v : ℕ → ℂ} {x : ℂ} {r s S e : ℝ}
    {p : ℂ[X]}

def Desc (p : ℂ[X]) (a : ℕ → ℂ) (d j : ℕ) (x : ℂ) (s : ℝ) :=
  ∀ i ≤ d, p.coeff i = (s:ℂ)*jet a d x 1 i*((1:ℂ)/2^j)^i

lemma Desc.scaled (hc : Desc p a d j x s) (hs : 0 ≤ s) (r : ℝ) :
    circle d r p.coeff = s*circle d (r/2^j) (jet a d x 1) := by
  unfold circle mass
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [hc i (Nat.le_of_lt_succ (mem_range.mp hi))]
  have he : (s:ℂ)*jet a d x 1 i*((1:ℂ)/2^j)^i =
      (↑(s*(1/(2:ℝ)^j)^i):ℂ)*jet a d x 1 i := by push_cast; ring
  dsimp only
  rw [he,positive_scale (by positivity),div_pow,div_pow]
  ring

lemma high (ap : Approx d k a v e) (hs : 0 < S)
    (hg : circle d 128 (shrink v e) ≤ 2^A*S) (he : (k+2:ℝ)*e ≤ S/2) :
    circle d 32 a < 2^(A+1)*S := by
  have ht := distance a (shrink v e) d (by norm_num : (0:ℝ) ≤ 32)
  have hf : circle d 32 (fun i => a i-shrink v e i) =
      circle d 32 (fun i => shrink v e i-a i) := by
    have h₁ : (fun i => a i-shrink v e i) = fun i => -(shrink v e i-a i) := by
      funext i; abel
    rw [h₁]
    simp only [circle,mass,components,Complex.neg_re,Complex.neg_im,abs_neg]
  have hm : circle d 32 (shrink v e) ≤ circle d 128 (shrink v e) := by
    unfold circle mass
    refine sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 32) (by norm_num : (32:ℝ) ≤ 128) i) (components_nonneg _)
  rw [hf] at ht
  rw [pow_succ]
  have h₀ := le_mul_of_one_le_left hs.le (show 1 ≤ (2:ℝ)^A from one_le_pow₀ (by norm_num))
  linarith [ap.distance]

lemma Desc.upper (hc : Desc p a d j x s) (hp : p.natDegree ≤ d) (hx : components x ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 20) :
    ‖p.eval z‖ ≤ circle d 32 a := by
  have hu : ‖p.eval z‖ ≤ circle d 20 p.coeff := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
    refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul,norm_pow]
    exact mul_le_mul (Complex.norm_le_abs_re_add_abs_im _)
      (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (components_nonneg _)
  rw [hc.scaled hs] at hu
  refine hu.trans ((mul_le_of_le_one_left (circle_nonneg d (by positivity) _) hs').trans
    (move _ _ (by norm_num) (by positivity) ?_))
  have hv := div_le_self (by norm_num : (0:ℝ) ≤ 20)
    (show 1 ≤ (2:ℝ)^j by exact one_le_pow₀ (by norm_num))
  linarith

theorem term (hp : p.natDegree ≤ d) (hc : Desc p a d j x s)
    (hx : components x ≤ 1) (hs : 1/2^j ≤ s) (hs' : s ≤ 1) (hj : j ≤ u)
    (ap : Approx d k a v e) (hS : S = circle d 1 v) (hS' : 0 < S)
    (hA : 1 ≤ A) (hg : circle d 128 (shrink v e) ≤ 2^A*S)
    (hk : k+2 ≤ 2^h) (hh : 2 ≤ h)
    (hq : q = 32*(u+8)*(A+4+h)) (ha : e*2^q ≤ S+e) (hK : K ≤ (u+1)*h) :
    ClearDisk.Term p d q (S*2^(A+K)/2^(2*q)) := by
  let H := (u+8)*(A+4)
  have hs₀ : 0 ≤ s := (by positivity : (0:ℝ) ≤ 1/2^j).trans hs
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := shortening_margins A u h hA hh
  rw [← hq] at h₁ h₂ h₃ h₄
  rw [Nat.mul_assoc] at h₃
  refine ⟨A,H,K,S,hS',?_,?_,h₁,h₄,h₂,(Nat.mul_le_mul_left 32 hK).trans h₃,le_refl _⟩
  · intro z hz
    have h₀ := small_start hk (show H+h+2 ≤ q by rw [hq]; exact set_degree hA hh u)
      ap.pos ha
    have h₅ : (2:ℝ) ≤ 2^(H+1) := le_self_pow₀ (by norm_num) (by omega)
    exact (hc.upper hp hx hs₀ hs' (mem_ball_zero_iff.mp hz).le).trans_lt
      (high ap hS' hg (h₀.trans (div_le_div_of_nonneg_left hS'.le (by norm_num) h₅)))
  · rw [hc.scaled hs₀,show 1/64/(2:ℝ)^j = 1/2^(j+6) by rw [pow_add]; ring]
    refine ((probe ap hS hA hg hk hh hq ha).2 j hj x hx).trans ?_
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using hs)
      (circle_nonneg d (by positivity) _)

end
end CertifiedRoots.DyadicRecovery.Shift
