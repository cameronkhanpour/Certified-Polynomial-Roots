import CertifiedRoots.AllRoots.Twiddles
import CertifiedRoots.DyadicRecovery.FFT
import CertifiedRoots.DyadicRecovery.Convolution

/-! Factoring a transform group into a low-index twiddle and three
chirps. The phase index and distance are natural numbers. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Chirp
open Twiddle Finset Polynomial DyadicRecovery
open scoped ComplexConjugate

def gap (i j : ℕ) := i-j+(j-i)

lemma identity (i j : ℕ) : i*i+j*j = 2*(i*j)+gap i j*gap i j := by
  rcases le_total i j with h|h
  · have e : j = i+gap i j := by unfold gap; omega
    nlinarith [congrArg (fun k => k^2) e,congrArg (fun k => i*k) e]
  · have e : i = j+gap i j := by unfold gap; omega
    nlinarith [congrArg (fun k => k^2) e,congrArg (fun k => k*j) e]

lemma norm_unit (a i : ℕ) : ‖unit a^i‖ = 1 := by
  rw [norm_pow,(primitive a).norm'_eq_one (by positivity),one_pow]

lemma reduction (f a : ℕ) : unit (f+a)^(2^a:ℕ) = unit f := by
  induction a with
  | zero => simp
  | succ a ih => rw [← Nat.add_assoc,pow_succ',pow_mul,squared,ih]

lemma square (f i j : ℕ) :
    unit (f+1)^(j*j) * conj (unit (f+1)^(gap i j*gap i j)) * unit (f+1)^(i*i) =
      unit f^(i*j) := by
  rw [mul_right_comm,mul_comm (unit _ ^ (j*j)),←pow_add,identity,pow_add,
    pow_mul,squared,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_unit]
  simp

lemma split (f a k j : ℕ) :
    unit (f+a)^((k%2^a)*j) * unit f^((k/2^a)*j) = (unit (f+a)^k)^j := by
  rw [←reduction f a,←pow_mul (unit (f+a)),←pow_add,←pow_mul,←Nat.mul_assoc,
    ←Nat.add_mul,Nat.mod_add_div]

def table (v : ℝ) (f k : ℕ) := power v (f+1) (k*k)
def first (v : ℝ) (f a l j : ℕ) := power v (f+a) (l*j) * table v f j
def factor (v : ℝ) (f a l i j : ℕ) :=
  first v f a l j * conj (table v f (gap i j)) * table v f i

def index (a : ℕ) (ω : ℂ) : ℕ :=
  if h : ω^(2^a:ℕ) = 1 then Classical.choose ((primitive a).eq_pow_of_pow_eq_one h) else 0

lemma index_spec {a : ℕ} {ω : ℂ} (h : ω^(2^a:ℕ) = 1) :
    index a ω < 2^a ∧ unit a ^ index a ω = ω := by
  rw [index,dite_eq_left h]
  exact Classical.choose_spec ((primitive a).eq_pow_of_pow_eq_one h)

def entry (v : ℝ) (f a : ℕ) (ω : ℂ) (j : ℕ) :=
  let k := index (f+a) ω
  factor v f a (k%2^a) (k/2^a) j

variable {v δ : ℝ}

private lemma join {x y u z : ℂ} {e : ℝ} (h : ‖x-u‖ ≤ e) (t : ‖y-z‖ ≤ δ)
    (hu : ‖u‖ = 1) (hz : ‖z‖ = 1) : ‖x*y-u*z‖ ≤ e*(1+δ)+δ := by
  have hy : ‖y‖ ≤ 1+δ := by linarith [norm_sub_norm_le y z]
  simpa only [one_mul] using Angles.product_error h t hu.le hy

theorem accurate (hv : 0 < v) (ht : v ≤ 1/1024) (hu : δ ≤ 1/16)
    (f a : ℕ) (hd : 64*((f+a:ℕ)+1:ℝ)*v ≤ δ) {ω : ℂ}
    (hr : ω^(2^(f+a):ℕ) = 1) (j : ℕ) :
    ‖entry v f a ω j - ω^j‖ ≤ 5*δ := by
  let k := index (f+a) ω
  let i := k/2^a
  let l := k%2^a
  have small (b : ℕ) (hb : b ≤ f+a+1) (t : ℕ) : ‖power v b t-unit b^t‖ ≤ δ := by
    have hg : 64*b*v ≤ δ := by
      refine le_trans ?_ hd
      apply mul_le_mul_of_nonneg_right _ hv.le
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact_mod_cast hb
    exact (power_error hv ht _ _ (hg.trans (by linarith))).trans hg
  have h1 := small (f+a) (by omega) (l*j)
  have h2 := small (f+1) (by omega) (j*j)
  have h3 := small (f+1) (by omega) (gap i j*gap i j)
  have h4 := small (f+1) (by omega) (i*i)
  have hδ := (norm_nonneg _).trans h1
  let t := unit (f+1)^(gap i j*gap i j)
  have hc : ‖conj (table v f (gap i j)) - conj t‖ ≤ δ := by
    rw [←map_sub,Complex.norm_conj]; exact h3
  have a1 : ‖first v f a l j - unit (f+a)^(l*j)*unit (f+1)^(j*j)‖ ≤ 21/10*δ :=
    (join h1 h2 (norm_unit ..) (norm_unit ..)).trans (by nlinarith)
  have a2 : ‖first v f a l j * conj (table v f (gap i j)) -
      unit (f+a)^(l*j)*unit (f+1)^(j*j)*conj t‖ ≤ 33/10*δ :=
    (join a1 hc (by simp only [norm_mul,norm_unit,one_mul]) (by rw [Complex.norm_conj]; exact norm_unit ..)).trans
      (by nlinarith)
  have a3 := join a2 h4 (by simp only [t,norm_mul,Complex.norm_conj,norm_unit,one_mul]) (norm_unit ..)
  have eq : unit (f+a)^(l*j)*unit (f+1)^(j*j)*conj t*unit (f+1)^(i*i) = ω^j := by
    unfold t i l k
    rw [mul_assoc _ (unit (f+1)^(j*j)),mul_assoc,square,split,(index_spec hr).2]
  rw [eq] at a3
  exact a3.trans (by nlinarith)

end CertifiedRoots.AllRoots.Chirp
