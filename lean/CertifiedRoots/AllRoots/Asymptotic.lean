import CertifiedRoots.AllRoots.Storage
import Mathlib.Analysis.Asymptotics.Theta

/-! An asymptotic statement for the full-span charge model. The degree
here is the degree after exact origin stripping. The row, spread, grid
and all traversal decisions may vary with the degree. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Work
open DyadicRecovery.Plan Asymptotics Filter

def Charged (b n : ℕ) (x : ℝ) := ∃ (a : Input) (g : ℕ) (s : Sweeps a g),
  a.n = n ∧ a.b = b ∧ a.τ ≤ 2100 ∧ a.Valid g ∧ a.span = a.L ∧ x = words s

lemma enough_degree (a : Input) (hτ : a.τ ≤ 2100) (hn : 58*(a.b+2116) ≤ a.n) :
    29*a.L < a.n := by
  have h : 12 < a.n.size := Nat.lt_size.mpr (by norm_num; omega)
  have hg (k : ℕ) (hk : 12 ≤ k) : 58*(k+1) < 2^k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => rw [pow_succ]; omega
  have lo := hg (a.n.size-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ a.n.size)] at lo
  have := Nat.lt_size.mp (by omega : a.n.size-1 < a.n.size)
  unfold Input.L
  omega

lemma log_size {n : ℕ} (hn : 0 < n) :
    Real.log ((n:ℝ)+1) ≤ n.size ∧ (n.size:ℝ) ≤ 4*Real.log ((n:ℝ)+1) := by
  have h : (n:ℝ)+1 ≤ 2^n.size := by exact_mod_cast Nat.lt_size_self n
  have le := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at le
  have lo : (2:ℝ)^n.size ≤ (n+1:ℝ)^2 := by
    have h2 : (2:ℝ)^n.size ≤ 2*n := by exact_mod_cast size_power hn
    nlinarith
  have ll := Real.log_le_log (by positivity) lo
  rw [Real.log_pow,Real.log_pow] at ll
  norm_num at ll
  have t : 0 ≤ (n.size:ℝ) := by positivity
  constructor
  · nlinarith [Real.log_two_lt_d9]
  · nlinarith [Real.log_two_gt_d9]

def coefficient (b : ℕ) := wordConstant * fixed b 2100

lemma bound {b n : ℕ} {x : ℝ} (h : Charged b n x) (hn : 58*(b+2116) ≤ n) :
    ‖x‖ ≤ 4*coefficient b * ‖(n:ℝ)*Real.log ((n:ℝ)+1)‖ ∧
    ‖(n:ℝ)*Real.log ((n:ℝ)+1)‖ ≤ 10*‖x‖ := by
  obtain ⟨a,g,s,rfl,rfl,hτ,hv,hs,rfl⟩ := h
  obtain ⟨upper,lower⟩ := words_fixed hv hs s
  specialize lower (enough_degree a hτ hn)
  have nn : 0 ≤ words s := by
    linarith [show 0 ≤ (a.n:ℝ)*a.n.size by positivity]
  have hg : 0 ≤ Real.log ((a.n:ℝ)+1) := Real.log_nonneg (by simp)
  simp only [Real.norm_eq_abs,abs_of_nonneg nn,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hg)]
  obtain ⟨l,u⟩ := log_size a.positive
  have hw : 0 ≤ wordConstant := by
    have := chart_nonneg; unfold wordConstant sweepConstant; positivity
  have lim : fixed a.b a.τ ≤ fixed a.b 2100 := by unfold fixed; gcongr
  have hp : 0 ≤ coefficient a.b := by unfold coefficient fixed; positivity
  constructor
  · refine upper.trans ?_
    calc
      _ ≤ coefficient a.b * (a.n*(a.n.size:ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lim hw) (by positivity)
      _ ≤ coefficient a.b * (a.n*(4*Real.log ((a.n:ℝ)+1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u (by positivity)) hp
      _ = _ := by ring
  · exact (mul_le_mul_of_nonneg_left l (by positivity)).trans lower

/-- Fixed requested tolerance, uniformly over all active rows. -/
theorem theta {b : ℕ} {w : ℕ → ℝ} (h : ∀ᶠ n in atTop, Charged b n (w n)) :
    w =Θ[atTop] (fun n : ℕ => (n:ℝ)*Real.log ((n:ℝ)+1)) := by
  have e := h.and (eventually_ge_atTop (58*(b+2116)))
  exact ⟨IsBigO.of_bound (4*coefficient b) (e.mono fun _ h => (bound h.1 h.2).1),
    IsBigO.of_bound 10 (e.mono fun _ h => (bound h.1 h.2).2)⟩

end CertifiedRoots.AllRoots.Work
