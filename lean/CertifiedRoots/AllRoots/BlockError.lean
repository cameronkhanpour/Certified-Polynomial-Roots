import CertifiedRoots.AllRoots.Clipping

/-! Simultaneous error control from a block of prior shortenings.
The same clearance terms pay both for the small-radius invariant
and for the protected zero-free disk. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Work
open Finset Polynomial DyadicRecovery.Shift DyadicRecovery.ClearDisk
variable {d q r : ℕ} {p : ℂ[X]} {t E F : ℝ}

def decay (q : ℕ) := (3*q+1)/2 + 100

private lemma one_loss (hr : q ≤ r) (h : Term p d r t) :
    t ≤ (circle d (1/64) p.coeff / 2^decay q) * (1/2^(r-q+2)) := by
  obtain ⟨A,H,K,S,hs,_,lo,hq,ha,hh,hk,le⟩ := h
  let M := circle d (1/64) p.coeff
  have hm : 0 ≤ M := circle_nonneg _ (by norm_num) _
  have high : S ≤ M*2^(H+1) := (div_le_iff₀ (by positivity)).mp lo
  have room : H+1+(A+K)+decay q+(r-q+2) ≤ 2*r := by unfold decay; omega
  refine le.trans ?_
  rw [div_mul_div_comm,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ M*2^(H+1) * 2^(A+K) * (2^decay q*2^(r-q+2)) := by gcongr
    _ = M*2^(H+1+(A+K)+decay q+(r-q+2)) := by simp only [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) room) hm

theorem accumulated (s : Finset ℕ) (loss : ℕ → ℝ)
    (below : ∀ i ∈ s, q ≤ i) (terms : ∀ i ∈ s, Term p d i (loss i)) :
    ∑ i ∈ s, loss i ≤ circle d (1/64) p.coeff / 2^decay q := by
  let f := fun i => i-q+2
  have inj : Set.InjOn f s := by
    intro i hi j hj e
    have := below i hi
    have := below j hj
    unfold f at e
    omega
  have hh := geometric (s.image f) (by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    unfold f; omega)
  rw [sum_image inj] at hh
  refine (sum_le_sum fun i hi => one_loss (below i hi) (terms i hi)).trans ?_
  rw [←mul_sum]
  exact mul_le_of_le_one_right (div_nonneg (circle_nonneg _ (by norm_num) _) (by positivity))
    (hh.trans (by norm_num))

/-- The floor allowance and the same collection of local charges
imply both conclusions of the block argument. -/
theorem protected_block (s : Finset ℕ) (loss : ℕ → ℝ)
    (below : ∀ i ∈ s, q ≤ i) (terms : ∀ i ∈ s, Term p d i (loss i))
    (err : E ≤ F + ∑ i ∈ s, loss i) :
    E ≤ F + circle d (1/64) p.coeff / 2^decay q ∧
    ∀ v : ℂ[X], p.natDegree ≤ d → v.natDegree ≤ d →
      circle d 32 (fun i => p.coeff i-v.coeff i) ≤ E →
      F ≤ circle d 1 p.coeff / 2^(3*d+4) →
      (∀ z ∈ Metric.ball (0:ℂ) 20, p.eval z ≠ 0) → ∀ x, v.eval x = 0 → 16 < ‖x‖ := by
  refine ⟨err.trans (add_le_add le_rfl (accumulated s loss below terms)),?_⟩
  intro v hp hv close floor far
  exact preserved hp hv far s loss terms (close.trans (err.trans (add_le_add floor le_rfl)))

lemma local_mass {a x : ℕ → ℂ} {k : ℕ} (ap : Approx d k a x E) :
    circle d (1/64) a ≤ circle d 1 x + E := by
  refine le_trans ?_ (add_le_add le_rfl ap.close)
  unfold circle DyadicRecovery.Shift.mass
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h := DyadicRecovery.components_add (a i-x i) (x i)
  rw [sub_add_cancel,←neg_sub (x i),show ∀ z : ℂ, DyadicRecovery.components (-z) =
    DyadicRecovery.components z by intro z; simp [DyadicRecovery.components]] at h
  simp only [one_pow,mul_one]
  refine (mul_le_of_le_one_right (DyadicRecovery.components_nonneg _)
    (pow_le_one₀ (by norm_num) (by norm_num))).trans ?_
  linarith [le_mul_of_one_le_right (DyadicRecovery.components_nonneg (x i-a i))
    (one_le_pow₀ (n:=i) (by norm_num : (1:ℝ) ≤ 32))]

theorem probe_ready {v : Sample} {a x : ℕ → ℂ} {k : ℕ}
    (record : v.records d x) (ap : Approx d k a x v.E)
    (limit : v.q ≤ q) (width : q ≤ d)
    (floor : F ≤ (v.S d:ℝ)/2^(20*d+200))
    (err : (v.E:ℝ) ≤ F + circle d (1/64) a / 2^decay q) :
    v.E * 2^v.q ≤ v.S d+v.E ∧ v.E ≤ v.S d ∧ v.E * 2^(v.q+1) ≤ v.S d+v.E := by
  have he : (v.E:ℝ) ≤ ((v.S d:ℝ)+v.E)/2^(v.q+1) := by
    have h := local_mass ap
    rw [←Sample.mass_eq record] at h
    have first : F ≤ ((v.S d:ℝ)+v.E)/2^(v.q+2) := by
      refine floor.trans ?_
      refine (div_le_div_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg v.E))
        (by positivity : (0:ℝ) ≤ 2^(20*d+200))).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have second : circle d (1/64) a/2^decay q ≤ ((v.S d:ℝ)+v.E)/2^(v.q+2) := by
      refine (div_le_div_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2^decay q)).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by unfold decay; omega))
    refine err.trans ((add_le_add first second).trans_eq ?_)
    rw [show v.q+2 = (v.q+1)+1 from rfl,pow_succ _ (v.q+1)]
    ring
  have high : v.E * 2^(v.q+1) ≤ v.S d+v.E := by
    exact_mod_cast (le_div_iff₀ (by positivity)).mp he
  have base := (Nat.mul_le_mul_left v.E
    (show 2 ≤ 2^(v.q+1) by exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ v.q+1))).trans high
  exact ⟨(Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_succ v.q))).trans high,by omega,high⟩

theorem stored_probe {v : Sample} {w : ℂ[X]} {k : ℕ}
    (record : v.records d w.coeff) (ap : Approx d k p.coeff w.coeff v.E)
    (nonzero : 1 ≤ v.q) (limit : v.q ≤ q) (width : q ≤ d)
    (hp : p.natDegree ≤ d) (hw : w.natDegree ≤ v.q)
    (s : Finset ℕ) (loss : ℕ → ℝ)
    (below : ∀ i ∈ s, q ≤ i) (terms : ∀ i ∈ s, Term p d i (loss i))
    (floor : F ≤ (v.S d:ℝ)/2^(20*d+200))
    (err : (v.E:ℝ) ≤ F + ∑ i ∈ s, loss i) :
    v.fits d p ∧ v.E*2^v.q ≤ v.S d+v.E ∧
    ((∀ z ∈ Metric.ball (0:ℂ) 20, p.eval z ≠ 0) → Traversal.clear w v.q) := by
  obtain ⟨invariant,protect⟩ := protected_block s loss below terms err
  obtain ⟨ready,le,small⟩ := probe_ready record ap limit width floor invariant
  refine ⟨Sample.stored record ap le,ready,?_⟩
  intro far
  have low : 3*(v.E:ℝ) ≤ v.S d := by
    have hit : 4*v.E ≤ v.S d+v.E := by
      rw [mul_comm]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (by omega : 2 ≤ v.q+1))).trans small
    exact_mod_cast (show 3*v.E ≤ v.S d by omega)
  have big : (v.S d:ℝ) ≤ circle d 1 p.coeff + v.E := by
    rw [Sample.mass_eq record]
    refine le_trans ?_ (add_le_add le_rfl ap.close)
    unfold circle DyadicRecovery.Shift.mass
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h := DyadicRecovery.components_add (w.coeff i - p.coeff i) (p.coeff i)
    rw [sub_add_cancel] at h
    simp only [one_pow,mul_one]
    linarith [le_mul_of_one_le_right (DyadicRecovery.components_nonneg (w.coeff i-p.coeff i))
      (one_le_pow₀ (n:=i) (by norm_num : (1:ℝ) ≤ 32))]
  have high : F ≤ circle d 1 p.coeff / 2^(3*d+4) := by
    refine floor.trans ?_
    have scale : (2:ℝ)^(3*d+4)*2 ≤ 2^(20*d+200) := by
      rw [←pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left scale (circle_nonneg _ (by norm_num) _))
    linarith [mul_le_mul_of_nonneg_right
      (show (v.S d:ℝ) ≤ 2*circle d 1 p.coeff by linarith) (show 0 ≤ (2:ℝ)^(3*d+4) by positivity)]
  have close : circle d 32 (fun i => p.coeff i-w.coeff i) ≤ (v.E:ℝ) := by
    refine le_trans ?_ ap.close
    unfold circle DyadicRecovery.Shift.mass
    apply sum_le_sum
    intro i _
    simp only [←neg_sub (w.coeff i) (p.coeff i),DyadicRecovery.components,Complex.neg_re,
      Complex.neg_im,abs_neg,le_refl]
  exact Traversal.clear_outer nonzero hw fun z hz =>
    (protect w hp (hw.trans (limit.trans width)) close high far z hz).le

end CertifiedRoots.AllRoots.Work
