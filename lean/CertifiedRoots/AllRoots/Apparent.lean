import CertifiedRoots.AllRoots.Potential
import CertifiedRoots.AllRoots.Levels

/-! From the integer clipping rule to the sum of geometric charges.
The hypotheses describe stored coefficients, their local error in
grid units, and the remaining number of levels in a jump. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Work
open DyadicRecovery.Plan Finset Polynomial
variable {d : ℕ} {a : Input} {g : ℕ}

def score (S Z : ℕ) := 1+(Z.size-S.size)

private lemma bits_bound {S Z : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (h : (Z:ℝ) ≤ 3*S*Real.exp (128*x)) : (score S Z:ℝ) ≤ 4+256*x := by
  by_cases hs : Z.size ≤ S.size
  · rw [score,Nat.sub_eq_zero_of_le hs,Nat.add_zero,Nat.cast_one]; linarith
  have pos : 0 < Z.size := by omega
  have lo : (2:ℝ)^(Z.size-1) ≤ Z := by
    exact_mod_cast (Nat.lt_size.mp (show Z.size-1 < Z.size by omega))
  have hi : (S:ℝ) ≤ 2^S.size := by exact_mod_cast (Nat.lt_size_self S).le
  have step : (2:ℝ)^(Z.size-1) ≤ 2^(S.size+2)*Real.exp (128*x) := by
    refine lo.trans (h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le))
    rw [pow_add]; linarith [Nat.cast_nonneg (α:=ℝ) S]
  have t := Real.log_le_log (by positivity) step
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_pow,Real.log_pow,
    Real.log_exp,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub pos,Nat.cast_one] at t
  have l : 1/2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at this; linarith
  rw [score,Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega)]
  rcases le_total (Z.size:ℝ) (S.size+3) with e|e
  · linarith
  · linarith [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr e)]

structure Sample where
  c : ℕ → ℕ
  E : ℕ
  u : ℕ
  q : ℕ

def Sample.S (v : Sample) (d : ℕ) := ∑ j ∈ range (d+1), v.c j
def Sample.Z (v : Sample) (d : ℕ) :=
  ∑ j ∈ range (d+1), 128^j*(v.c j - (v.E+32^j-1)/32^j)
def Sample.A (v : Sample) (d : ℕ) := score (v.S d) (v.Z d)

/-- Error in the weighted component norm. Zero padding is permitted. -/
def Sample.fits (v : Sample) (d : ℕ) (p : ℂ[X]) :=
  (∑ j ∈ range (d+1), |(v.c j:ℝ)-DyadicRecovery.components (p.coeff j)| * 32^j) ≤ v.E ∧
    v.E ≤ v.S d

lemma Sample.limits {p : ℂ[X]} (v : Sample) (h : v.fits d p) :
    DyadicRecovery.weight p.coeff d ≤ 2*(v.S d:ℝ) ∧ (v.Z d:ℝ) ≤ 3/2*DyadicRecovery.mass d 128 p := by
  have he := h.1
  have hu : (v.E:ℝ) ≤ v.S d := by exact_mod_cast h.2
  constructor
  · refine le_trans (b:=(v.S d:ℝ)+v.E) ?_ (by linarith)
    refine le_trans ?_ (add_le_add le_rfl he)
    unfold DyadicRecovery.weight S
    rw [Nat.cast_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have h1 := neg_le_abs ((v.c i:ℝ)-DyadicRecovery.components (p.coeff i))
    linarith [le_mul_of_one_le_right (abs_nonneg ((v.c i:ℝ)-DyadicRecovery.components (p.coeff i)))
      (one_le_pow₀ (n:=i) (by norm_num : (1:ℝ) ≤ 32))]
  · rw [Z,Nat.cast_sum,DyadicRecovery.mass,mul_sum]
    refine sum_le_sum fun j hj => ?_
    let k := (v.E+32^j-1)/32^j
    have step : (v.c j:ℝ)-DyadicRecovery.components (p.coeff j) ≤ k := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (32:ℝ)^j)
      refine (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans ?_
      refine (single_le_sum (f:=fun i => |(v.c i:ℝ)-DyadicRecovery.components (p.coeff i)| * 32^i)
        (fun _ _ => by positivity) hj).trans (he.trans ?_)
      exact_mod_cast (show v.E ≤ k*32^j from DyadicRecovery.Ring.up (by positivity))
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm,← mul_assoc (3/2:ℝ)]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (DyadicRecovery.components_bound _)) (by positivity)
    change (↑(v.c j-k):ℝ) ≤ _
    rcases le_total k (v.c j) with h|h
    · rw [Nat.cast_sub h]; linarith
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]; exact DyadicRecovery.components_nonneg _

lemma potential_nonneg (p : ℂ[X]) (c : ℂ) {R : ℝ} (hr : 0 < R) :
    0 ≤ potential p c R := by
  rw [potential,← Multiset.sum_map_toList]
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
  unfold DyadicRecovery.Charge.weight; split
  · norm_num
  · exact le_min zero_le_one (div_nonneg hr.le dist_nonneg)

theorem apparent (v : Sample) (p : ℂ[X]) (hp : p.natDegree ≤ d) (c : ℂ)
    {R : ℝ} (hr : 0 < R) (b : ℂ) (h : v.fits d (shift p c R b)) :
    (v.A d:ℝ) ≤ 4+256*potential p c R := by
  obtain ⟨s,z⟩ := v.limits h
  have m := (unit_mass _ ((shift_degree ..).trans hp)).trans s
  refine bits_bound (potential_nonneg p c hr) (z.trans ?_)
  refine (mul_le_mul_of_nonneg_left (mass_potential p hp c hr b) (by norm_num : (0:ℝ) ≤ 3/2)).trans ?_
  linarith [mul_le_mul_of_nonneg_right m (Real.exp_pos (128*potential p c R)).le]

end CertifiedRoots.AllRoots.Work
