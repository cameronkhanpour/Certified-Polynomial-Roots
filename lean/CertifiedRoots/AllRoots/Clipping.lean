import CertifiedRoots.AllRoots.ShortWork
import CertifiedRoots.DyadicRecovery.Block

/-! From integer component sums and ceilings to the clipped complex
polynomial used in the descent, clearance and cost estimates. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Work
open Finset Polynomial DyadicRecovery.Shift

lemma ceil_eq (E m : ℕ) (hm : 0 < m) :
    ⌈(E:ℝ)/m⌉ = (↑((E+m-1)/m:ℕ):ℤ) := by
  let k := (E+m-1)/m
  have bound : k*m < E+m := lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)
  have high : E ≤ k*m := DyadicRecovery.Ring.up hm
  have pos : 0 < (m:ℝ) := by positivity
  rw [Int.ceil_eq_iff]
  push_cast
  constructor
  · rw [lt_div_iff₀ pos,sub_mul,one_mul,sub_lt_iff_lt_add]
    exact_mod_cast bound
  · rw [div_le_iff₀ pos]; exact_mod_cast high

lemma clipped_eq (c E j : ℕ) :
    DyadicRecovery.clipped c E (32^j) = ↑(c-(E+32^j-1)/32^j:ℕ) := by
  have h := ceil_eq E (32^j) (by positivity)
  rw [Nat.cast_pow,Nat.cast_ofNat] at h
  rw [DyadicRecovery.clipped,h,Int.cast_natCast]
  by_cases e : (E+32^j-1)/32^j ≤ c
  · rw [Nat.cast_sub e,max_eq_right (sub_nonneg.mpr (by exact_mod_cast e))]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge e),Nat.cast_zero,
      max_eq_left (sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge e)))]

namespace Sample
variable {d k h j K : ℕ} {v : Sample} {a x : ℕ → ℂ} {p : ℂ[X]}

/-- Grid units. The same vector is used in the integer and complex
tests, including padding and all clipped-to-zero terms. -/
def records (v : Sample) (d : ℕ) (x : ℕ → ℂ) :=
  ∀ i ≤ d, (v.c i:ℝ) = DyadicRecovery.components (x i)

lemma mass_eq (r : v.records d x) : (v.S d:ℝ) = circle d 1 x := by
  rw [S,Nat.cast_sum,circle,DyadicRecovery.Shift.mass]
  exact sum_congr rfl fun i hi => by
    rw [r i (Nat.le_of_lt_succ (mem_range.mp hi)),one_pow,mul_one]

lemma trimmed (r : v.records d x) : (v.Z d:ℝ) = circle d 128 (shrink x v.E) := by
  rw [Z,Nat.cast_sum,circle,DyadicRecovery.Shift.mass]
  refine sum_congr rfl fun i hi => ?_
  rw [(scaling (Nat.cast_nonneg _) x i).1,←r i (Nat.le_of_lt_succ (mem_range.mp hi)),
    clipped_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]

lemma scored (r : v.records d x) (pos : 0 < v.S d) :
    circle d 128 (shrink x v.E) ≤ 2^(v.A d)*(v.S d:ℝ) := by
  rw [←trimmed r]
  exact_mod_cast initial_score (v.Z d) (v.S d) pos

lemma stored (r : v.records d x) (ap : Approx d k p.coeff x v.E)
    (le : v.E ≤ v.S d) : v.fits d p := by
  refine ⟨le_trans ?_ ap.close,le⟩
  unfold circle DyadicRecovery.Shift.mass
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [r i (Nat.le_of_lt_succ (mem_range.mp hi)),abs_le]
  have tx := DyadicRecovery.components_add (x i - p.coeff i) (p.coeff i)
  rw [sub_add_cancel] at tx
  have ty := DyadicRecovery.components_add (p.coeff i - x i) (x i)
  rw [sub_add_cancel,←neg_sub (x i),show ∀ z : ℂ, DyadicRecovery.components (-z) =
      DyadicRecovery.components z by intro z; simp [DyadicRecovery.components]] at ty
  constructor <;> linarith

def update (v : Sample) (d k : ℕ) :=
  (k+2)*v.E + (v.S d+2^(2*v.q-v.A d)-1)/2^(2*v.q-v.A d)

lemma positive (v : Sample) (d : ℕ) : 1 ≤ v.A d := by unfold A score; omega

theorem shorten (r : v.records d x) (ap : Approx d k a x v.E)
    (pos : 0 < v.S d) (hk : k+2 ≤ 2^h) (hh : 2 ≤ h)
    (hq : v.q = 32*(v.u+8)*(v.A d+4+h))
    (small : v.E*2^v.q ≤ v.S d+v.E) (keep : ℕ) (hk' : v.q ≤ keep) :
    circle d 32 (fun i => (if i < keep then x i else 0)-a i) ≤ (v.update d k:ℝ) := by
  have ha : v.A d ≤ 2*v.q := by rw [hq]; nlinarith
  have h' := (probe ap (mass_eq r) (v.positive d) (scored r pos) hk hh hq
    (by exact_mod_cast small)).1 keep hk'
  refine h'.trans ?_
  unfold update
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  apply add_le_add le_rfl
  rw [show (4:ℝ) = 2^2 by norm_num,←pow_mul,
    show (2:ℝ)^(2*v.q) = 2^(v.A d)*2^(2*v.q-v.A d) by
      rw [←pow_add,Nat.add_sub_of_le ha],mul_div_mul_left _ _ (by positivity),
    div_le_iff₀ (by positivity)]
  exact_mod_cast (show v.S d ≤ (v.S d+2^(2*v.q-v.A d)-1)/2^(2*v.q-v.A d)*2^(2*v.q-v.A d)
    from DyadicRecovery.Ring.up (by positivity))

theorem clearance (r : v.records d x) (ap : Approx d k a x v.E)
    (pos : 0 < v.S d) (hk : k+2 ≤ 2^h) (hh : 2 ≤ h)
    (hq : v.q = 32*(v.u+8)*(v.A d+4+h))
    (small : v.E*2^v.q ≤ v.S d+v.E)
    {z : ℂ} {s : ℝ} (hp : p.natDegree ≤ d) (hc : Desc p a d j z s)
    (hz : DyadicRecovery.components z ≤ 1) (hs : 1/2^j ≤ s) (hs' : s ≤ 1) (hj : j ≤ v.u)
    (hK : K ≤ (v.u+1)*h) :
    DyadicRecovery.ClearDisk.Term p d v.q ((v.S d:ℝ)*2^(v.A d+K)/2^(2*v.q)) :=
  term hp hc hz hs hs' hj ap (mass_eq r) (by exact_mod_cast pos) (v.positive d)
    (scored r pos) hk hh hq (by exact_mod_cast small) hK

end Sample
end CertifiedRoots.AllRoots.Work
