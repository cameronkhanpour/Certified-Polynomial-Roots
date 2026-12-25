import CertifiedRoots.AllRoots.Paths

/-! From the sparse quotient estimate to the disk path estimate.
The straight path constructed in Disks supplies the sparse estimate
from Sparse and the derivative identity from FactorCalculus. -/
noncomputable section
namespace CertifiedRoots.AllRoots
open Finset Polynomial DyadicRecovery.Rows

private def phase (z : ℂ) := (‖z‖ : ℂ) / z

private theorem phase_bound (z : ℂ) : ‖phase z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [phase,hz]
  simp [phase, div_self (norm_ne_zero_iff.mpr hz)]

private theorem align (z : ℂ) : phase z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  exact div_mul_cancel₀ _ hz

private theorem velocity {t u : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u < 1)
    (z : ℂ) (hz : ‖z‖ ≤ u) : (1-u)*‖z/(1+t*z)‖ ≤ ‖z‖ := by
  have h : 1-u ≤ ‖1+(t:ℂ)*z‖ := by
    have tri := norm_sub_le (1+(t:ℂ)*z) ((t:ℂ)*z)
    rw [add_sub_cancel_right,norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ht.1] at tri
    linarith [mul_le_of_le_one_left (norm_nonneg z) ht.2]
  refine (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans ?_
  rw [norm_div,mul_div_cancel₀ _ ((sub_pos.mpr hu).trans_le h).ne']

/-- For straight paths d are the relative displacements. The i-th
row of B is minus the moving root times its complementary product. -/
structure FactorPath (n : ℕ) (p q : ℂ[X]) (g u : ℝ) where
  a : ℝ → ℂ[X]
  v : ℝ → ℂ[X]
  d : Fin n → ℂ
  B : ℝ → Fin n → ℂ[X]
  start : a 0 = p
  stop : a 1 = q
  deriv : ∀ j t, HasDerivAt (fun x => (a x).coeff j) ((v t).coeff j) t
  cont : ∀ j, Continuous (fun x => (v x).coeff j)
  components : ∀ i, ‖d i‖ ≤ u
  energy : (∑ i, ‖d i‖^2) * ((n:ℝ)*(n+1)/2) ≤ g^2
  rule : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ j ≤ n,
    (v t).coeff j = ∑ i, d i/(1+t*d i) * (B t i).coeff j
  sparse : ∀ R : ℝ, 0 < R → ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s ⊆ range (n+1),
    ∀ w : ℕ → ℂ, (∀ j, ‖w j‖ ≤ 1) →
    ∃ b ⊆ range (n+1), b.card = s.card ∧
      ∑ i, ‖∑ j ∈ s, (B t i).coeff j * (w j * (R:ℂ)^j)‖^2 ≤
        (n:ℝ)*(n+1)/2 * (∑ j ∈ b, wt R (a t) j)^2

theorem relative_speed {n : ℕ} (a v : ℂ[X]) (B : Fin n → ℂ[X]) (d vel : Fin n → ℂ)
    {R g u : ℝ} (hr : 0 < R) (hg : 0 ≤ g) (hu : u < 1) (s : Finset ℕ)
    (hs : s ⊆ range (n+1)) (control : ∀ i, (1-u)*‖vel i‖ ≤ ‖d i‖)
    (energy : (∑ i, ‖d i‖^2)*((n:ℝ)*(n+1)/2) ≤ g^2)
    (rule : ∀ j ≤ n, v.coeff j = ∑ i, vel i * (B i).coeff j)
    (sparse : ∀ w : ℕ → ℂ, (∀ j, ‖w j‖ ≤ 1) →
      ∃ b ⊆ range (n+1), b.card = s.card ∧
        ∑ i, ‖∑ j ∈ s, (B i).coeff j * (w j * (R:ℂ)^j)‖^2 ≤
          (n:ℝ)*(n+1)/2 * (∑ j ∈ b, wt R a j)^2) :
    ∃ b ⊆ range (n+1), b.card = s.card ∧
      (1-u) * ∑ i ∈ s, wt R v i ≤ g * ∑ i ∈ b, wt R a i := by
  let w := fun j => phase ((v).coeff j)
  let op := fun i => ∑ j ∈ s, (B i).coeff j * (w j * (R:ℂ)^j)
  obtain ⟨b,hb,eq,test⟩ := sparse w (fun _ => phase_bound _)
  let P := ∑ j ∈ b, wt R (a) j
  have hp : 0 ≤ P := sum_nonneg (fun i _ => pos hr _ _)
  have expr : ∑ i, vel i * op i = ((∑ j ∈ s, wt R (v) j : ℝ) : ℂ) := by
    unfold op
    simp only [mul_sum,← mul_assoc,Complex.ofReal_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [← sum_mul,← sum_mul]
    change (∑ i, vel i * (B i).coeff j) * w j * _ = _
    rw [← rule j (Nat.le_of_lt_succ (mem_range.mp (hs hj))),
      mul_comm _ (w j),align,wt,Complex.ofReal_mul,Complex.ofReal_pow]
  refine ⟨b,hb,eq,?_⟩
  have posv : 0 ≤ ∑ j ∈ s, wt R (v) j := sum_nonneg fun i _ => pos hr _ _
  have mass := norm_sum_le (univ : Finset (Fin n)) (fun i => vel i * op i)
  rw [expr,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg posv] at mass
  refine (mul_le_mul_of_nonneg_left mass (sub_pos.mpr hu).le).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ i, ‖d i‖*‖op i‖ := by
      apply sum_le_sum
      intro i _
      rw [norm_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (control i) (norm_nonneg _)
    _ ≤ g*P := by
      apply le_of_sq_le_sq _ (mul_nonneg hg hp)
      refine (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖d i‖) (fun i => ‖op i‖)).trans ?_
      refine (mul_le_mul_of_nonneg_left test (sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
      rw [← mul_assoc,mul_pow]
      exact mul_le_mul_of_nonneg_right energy (sq_nonneg _)

def FactorPath.motion {n : ℕ} {p q : ℂ[X]} {g u : ℝ} (f : FactorPath n p q g u)
    (hg : 0 ≤ g) (hu : u < 1) : Motion n p q g u where
  a := f.a
  v := f.v
  start := f.start
  stop := f.stop
  deriv := f.deriv
  cont := f.cont
  speed := by
    intro R hr t ht s hs
    exact relative_speed (f.a t) (f.v t) (f.B t) f.d (fun i => f.d i/(1+t*f.d i))
      hr hg hu s hs (fun i => velocity ht hu _ (f.components i)) f.energy
      (f.rule t ht) (f.sparse R hr t ht s hs)

end CertifiedRoots.AllRoots
