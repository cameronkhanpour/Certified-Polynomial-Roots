import CertifiedRoots.DyadicRecovery.Angles
import CertifiedRoots.DyadicRecovery.Convert
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Half-angle grid generation and the binary recurrence for a table
of all the roots of unity, including nonprimitive directions. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Twiddle
open Real DyadicRecovery.Angles DyadicRecovery.Conversion
variable {v : ℝ}

def floorGrid (v x : ℝ) := v * ⌊x/v⌋

lemma bounds (hv : 0 < v) (x : ℝ) : floorGrid v x ≤ x ∧ x ≤ floorGrid v x+v := by
  have a := (le_div_iff₀ hv).mp (Int.floor_le (x/v))
  have b := (div_lt_iff₀ hv).mp (Int.lt_floor_add_one (x/v))
  unfold floorGrid
  constructor <;> linarith

def half (v : ℝ) (z : ℂ) : ℂ :=
  let x := floorGrid v (Real.sqrt ((1+z.re)/2))
  ⟨x,floorGrid v (z.im/(2*x))⟩

lemma check (hv : 0 < v) (ht : v ≤ 1/1024) (z : ℂ) (hz : 0 ≤ z.re) :
    Step v z.re z.im (half v z).re (half v z).im := by
  let t := (1+z.re)/2
  have h : 0 ≤ t := by unfold t; linarith
  have low : 1/2 ≤ Real.sqrt t := le_sqrt_of_sq_le (by unfold t; linarith)
  let x := floorGrid v (Real.sqrt t)
  obtain ⟨le,ge⟩ := bounds hv (Real.sqrt t)
  have hx : 0 < x := by unfold x; linarith
  have pos : 0 < 2*x := by positivity
  obtain ⟨a,b⟩ := bounds hv (z.im/(2*x))
  refine ⟨hx.le,?_,?_,?_,?_⟩
  · exact (pow_le_pow_left₀ hx.le le 2).trans_eq (Real.sq_sqrt h)
  · exact (Real.sq_sqrt h).symm.le.trans (pow_le_pow_left₀ (sqrt_nonneg _) ge 2)
  · exact (mul_comm _ _).le.trans ((le_div_iff₀ pos).mp a)
  · exact ((div_le_iff₀ pos).mp b).trans_eq (mul_comm ..)

def chain (v : ℝ) : ℕ → ℂ
  | 0 => Complex.I
  | i+1 => half v (chain v i)

lemma chain_good (hv : 0 < v) (ht : v ≤ 1/1024) (a : ℕ) :
    Good v (π/2/2^a) (chain v a).re (chain v a).im := by
  have h (i : ℕ) : 0 ≤ (chain v i).re := by
    induction i with
    | zero => simp [chain]
    | succ i ih => exact (check hv ht _ ih).pos
  exact successive hv.le ht (fun i => (chain v i).re) (fun i => (chain v i).im)
    rfl rfl (fun i => check hv ht _ (h i)) a

def unit (a : ℕ) := Complex.exp (2*π*Complex.I/(2:ℂ)^a)

lemma primitive (a : ℕ) : IsPrimitiveRoot (unit a) (2^a) := by
  simpa [unit] using Complex.isPrimitiveRoot_exp (2^a) (by positivity)

lemma squared (a : ℕ) : unit (a+1)^2 = unit a := by
  rw [unit,←Complex.exp_nat_mul,unit]
  congr 1
  rw [pow_succ]
  push_cast
  field_simp

def generator (v : ℝ) : ℕ → ℂ
  | 0 => 1
  | 1 => -1
  | a+2 => chain v a

lemma generator_error (hv : 0 < v) (ht : v ≤ 1/1024) (a : ℕ) :
    ‖generator v a - unit a‖ ≤ 26*v := by
  match a with
  | 0 =>
    have h : unit 0 = 1 := by simpa using (primitive 0).pow_eq_one
    rw [generator,h,sub_self,norm_zero]; positivity
  | 1 =>
    have h : unit 1 = -1 := by
      rw [unit,pow_one,show 2*π*Complex.I/2 = π*Complex.I by ring,Complex.exp_pi_mul_I]
    rw [generator,h,sub_self,norm_zero]; positivity
  | a+2 =>
    have h : unit (a+2) = Complex.exp ((↑(π/2/2^a:ℝ):ℂ)*Complex.I) := by
      rw [unit,pow_add]; push_cast; congr 1; field_simp
    rw [generator,h]
    exact step_distance (chain_good hv ht _)

def power (v : ℝ) : ℕ → ℕ → ℂ
  | 0, _ => 1
  | a+1, i =>
    let x := power v a (i/2)
    if i%2 = 0 then x else down v (x*generator v (a+1))

theorem power_error (hv : 0 < v) (ht : v ≤ 1/1024) (a i : ℕ) (h : 64*a*v ≤ 1) :
    ‖power v a i - unit a ^ i‖ ≤ 64*a*v := by
  induction a generalizing i with
  | zero =>
    have h : unit 0 = 1 := by simpa using (primitive 0).pow_eq_one
    simp [power,h]
  | succ a ih =>
    rw [Nat.cast_succ] at h ⊢
    have le : 64*a*v ≤ 64*(a+1)*v := by linarith
    have e : unit (a+1)^i = unit a^(i/2) * unit (a+1)^(i%2) := by
      rw [←squared a,←pow_mul,←pow_add,add_comm (2*(i/2)),Nat.mod_add_div]
    rw [e,power]
    rcases Nat.mod_two_eq_zero_or_one i with even|odd
    · rw [ite_eq_left even,even,pow_zero,mul_one]
      exact (ih _ (le.trans h)).trans le
    · rw [ite_eq_right (by omega : ¬i%2 = 0),odd,pow_one]
      exact next_power hv.le a (le.trans h) _ _ _ _ _
        (by rw [norm_pow,(primitive a).norm'_eq_one (by positivity),one_pow])
        ((primitive _).norm'_eq_one (by positivity)) (ih _ (le.trans h))
        (generator_error hv ht _) (floor_error hv _)

/-- Indexing by a direction just reads its unique table entry. -/
def lookup (v : ℝ) (a : ℕ) (ω : ℂ) : ℂ :=
  if h : ω^(2^a:ℕ) = 1 then power v a (Classical.choose ((primitive a).eq_pow_of_pow_eq_one h))
  else 0

lemma lookup_pow (v : ℝ) {a i : ℕ} (hi : i < 2^a) :
    lookup v a (unit a^i) = power v a i := by
  have h : (unit a^i)^(2^a:ℕ) = 1 := by
    rw [←pow_mul,mul_comm,pow_mul,(primitive a).pow_eq_one,one_pow]
  rw [lookup,dite_eq_left h]
  have eq := Classical.choose_spec ((primitive a).eq_pow_of_pow_eq_one h)
  exact congrArg _ ((primitive a).pow_inj eq.1 hi eq.2)

theorem lookup_error (hv : 0 < v) (ht : v ≤ 1/1024) (a : ℕ) (h : 64*a*v ≤ 1)
    {ω : ℂ} (hw : ω^(2^a:ℕ) = 1) : ‖lookup v a ω - ω‖ ≤ 64*a*v := by
  obtain ⟨i,hi,rfl⟩ := (primitive a).eq_pow_of_pow_eq_one hw
  rw [lookup_pow v hi]
  exact power_error hv ht _ _ h

end CertifiedRoots.AllRoots.Twiddle
