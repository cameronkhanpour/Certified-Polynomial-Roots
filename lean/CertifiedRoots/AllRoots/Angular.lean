import CertifiedRoots.AllRoots.Radial

/-! The ring transform runs on the P_fft grid. The input is the
normalized coefficient row. Only a single floor is taken on each
folded bucket, before the grouped transform. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Transform
open DyadicRecovery DyadicRecovery.Conversion DyadicRecovery.Angles
variable {r μ : ℝ} {a K τ s T W : ℕ} {ω : ℂ}

def mesh (W T τ s : ℕ) : ℝ := 1/2^(W+8*T+τ+s+48)

def pre (v : ℝ) (a K : ℕ) (x : ℕ → ℂ) (r μ : ℝ) (j i : ℕ) :=
  down v (fold a K (fun k => x k*weights r μ v k j) i)

def row (a b W T τ s K : ℕ) (x : ℕ → ℂ) (r μ : ℝ) (ω : ℂ) (j : ℕ) :=
  let v := mesh W T τ s
  applyGrid v (chunks b a) (pre v a K x r μ j) ω

theorem correct (hr : 0 ≤ r) (hμ : 0 ≤ μ) (hg : (r+μ)^K ≤ 2^s)
    (ht : K < 2^T) (ha : a ≤ T+4) (hω : ω^(2^a:ℕ) = 1)
    {x : ℕ → ℂ} (hx : ∀ k ≤ K, ‖x k‖ ≤ 2^τ) (b W j : ℕ) :
    ‖row a b W T τ s K x r μ ω j - jet (fun k => x k*ω^k) K r μ j‖ ≤ 1/2^(W+4) := by
  let v := mesh W T τ s
  have hv : 0 < v := by unfold v mesh; positivity
  let z := fun k => x k * exactEntry r μ k j
  let y := fun k => x k * weights r μ v k j
  let E := 2^(τ+3*T+s+3)*v
  let B : ℝ := 2^(τ+T+s)
  let δ : ℝ := 64*(a+1)*v
  have small : v ≤ 1/1024 := by
    unfold v mesh
    apply one_div_le_one_div_of_le (by norm_num)
    exact (by norm_num : (1024:ℝ) ≤ 2^10).trans (dyadic_compare (by omega))
  have low : δ ≤ 1/16 := by
    have h : (a:ℝ)+1 ≤ 2^a := by exact_mod_cast Nat.lt_two_pow_self (n:=a)
    unfold δ v mesh
    rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    refine le_trans ?_ (dyadic_compare (show a+10 ≤ W+8*T+τ+s+48 by omega))
    rw [pow_add]; linarith
  have e (i : ℕ) : ‖pre v a K x r μ j i - fold a K z i‖ ≤ E := by
    have t := Fold.bucket_error (T:=T) (s:=s) x y (bucket a) (bucket a i)
      (fun k => exactEntry r μ k j) (fun k => weights r μ v k j) 1 (by simp)
      hv ht hx (fun k hk => accumulate hr hμ hv hg ht hk j)
      (fun k _ => by simp [y]; positivity)
    simpa only [pre,fold,z,y,E,div_one] using t
  have hb : mass a (fold a K z) ≤ B := by
    rw [fold_mass]
    apply Fold.weight_bound _ _ ht
    intro k hk
    unfold z
    rw [norm_mul,pow_add]
    exact mul_le_mul (hx k hk) (weight_le hr hμ hg hk j) (by positivity) (by positivity)
  have hw := Complex.norm_eq_one_of_pow_eq_one hω (by positivity)
  obtain ⟨len,pos⟩ := partition b a
  have hd : 64*(((chunks b a).sum:ℝ)+1)*v ≤ δ := by
    rw [len]
  have high := estimate hv small low (e:=E) (B:=B) (chunks b a) hd (fold a K z)
    (pre v a K x r μ j) (fun i _ => e i) (by rwa [len]) hw (by rwa [len])
  rw [len] at high
  have st := steps v δ B E (chunks b a) fun f hf => (pos f hf).1
  rw [len] at st
  rw [←exact_jet x K hω]
  exact high.trans (angular_budget ha rfl rfl rfl rfl st)

lemma growth (hr : 0 ≤ r) (hμ : 0 ≤ μ) (bound : (K:ℝ)*(r+μ-1) ≤ (s:ℝ)/2) :
    (r+μ)^K ≤ 2^s := by
  have h : r+μ ≤ Real.exp (r+μ-1) := by linarith [Real.add_one_le_exp (r+μ-1)]
  refine (pow_le_pow_left₀ (by positivity) h K).trans ?_
  rw [←Real.exp_nat_mul,←Real.exp_log (by positivity : 0 < (2:ℝ)^s),Real.log_pow,
    Real.exp_le_exp]
  have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at h2
  nlinarith [Nat.cast_nonneg (α:=ℝ) s]

end CertifiedRoots.AllRoots.Transform
