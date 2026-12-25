import CertifiedRoots.AllRoots.Apparent

/-! Combining the clipped integer score with the actual jump schedule.
A probe pays for q times the square of the bit length at its last
full ancestor. The height at a descendant can drop by at most one. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Work
open Finset DyadicRecovery.Plan
variable {a : Input} {g m i l d : ℕ}

theorem inside (a : Input) (g : ℕ) (hl : 12 < l) (hi : l ≤ i)
    (hu : i ≤ l + stride a g l) : h a g l ≤ h a g i + 1 := by
  unfold stride at hu
  have hd : cap a g / (l-12) < (cap a g / (i-12)+1)*2 := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    have b := (Nat.div_lt_iff_lt_mul (by omega : 0 < i-12)).mp
      (Nat.lt_succ_self (cap a g / (i-12)))
    rw [mul_assoc]
    exact b.trans_le (Nat.mul_le_mul_left _ (by omega))
  have length : len a g l+2 ≤ 2*(len a g i+2) := by
    simp only [len,show ¬l ≤ 12 by omega,show ¬i ≤ 12 by omega,ite_false]
    omega
  exact Nat.size_le.mpr (by rw [pow_succ']; have := Nat.lt_size_self (len a g i+2); unfold h; omega)

def Sample.used (a : Input) (g d i : ℕ) (v : Sample) :=
  v.q = 0 ∨ ∃ l, 12 < l ∧ l ≤ i ∧ i ≤ l + stride a g l ∧ v.u ≤ (h a g l)^3 ∧
    v.q ≤ 32*(v.u+8)*(v.A d+4+h a g l)

def Sample.cost (a : Input) (g i : ℕ) (v : Sample) :=
  (v.q:ℝ)*(1+h a g i)^2

theorem single_probe (b : Pass d) (k : ℕ) (c : ℂ) (v : Sample)
    (paid : v.used a g d k)
    (fit : v.q ≠ 0 → ∃ z, v.fits d (shift b.p c (radius k) z)) :
    v.cost a g k ≤ 75000 * (weight a g k * (1+potential b.p c (radius k))) := by
  have hr : 0 < radius k := mul_pos (by norm_num) (Traversal.side_pos _)
  let P := potential b.p c (radius k)
  have hp : 0 ≤ P := potential_nonneg _ _ hr
  let H := 1+(h a g k:ℝ)
  have h1 : 1 ≤ H := by unfold H; simp
  have h0 := zero_le_one.trans h1
  change (v.q:ℝ)*H^2 ≤ 75000*(H^6*(1+P))
  by_cases hq : v.q = 0
  · rw [hq,Nat.cast_zero,zero_mul]; positivity
  obtain ⟨l,hl,hk,hu,steps,q⟩ := paid.resolve_left hq
  obtain ⟨z,fit⟩ := fit hq
  have hA : (v.A d:ℝ) ≤ 4+256*P := apparent v b.p b.degree c hr z fit
  have bound : (h a g l:ℝ) ≤ H := by
    unfold H; rw [add_comm]; exact_mod_cast inside a g hl hk hu
  have first : (v.u:ℝ)+8 ≤ 9*H^3 := by
    have limit : (v.u:ℝ) ≤ (h a g l:ℝ)^3 := by exact_mod_cast steps
    linarith [limit.trans (pow_le_pow_left₀ (by positivity) bound 3),
      one_le_pow₀ (n:=3) h1]
  have second : (v.A d:ℝ)+4+h a g l ≤ 256*H*(1+P) := by
    nlinarith [mul_le_mul_of_nonneg_right h1 hp]
  have hq' : (v.q:ℝ) ≤ 32*(v.u+8:ℝ)*(v.A d+4+(h a g l:ℝ)) := by exact_mod_cast q
  have t := hq'.trans (mul_le_mul (mul_le_mul_of_nonneg_left first (by norm_num : (0:ℝ) ≤ 32))
    second (by positivity) (by positivity))
  linarith [mul_le_mul_of_nonneg_right t (sq_nonneg H),
    show 0 ≤ H^6*(1+P) by positivity]

def shortWork (a : Input) (g m : ℕ) (b : Pass (a.degree g)) (v : ℕ → ℂ → Sample) :=
  ∑ i ∈ range m, ∑ c ∈ centers b (i+1), (v (i+1) c).cost a g (i+1)

lemma potential_eq (b : Pass d) (c : ℂ) (R : ℝ) :
    potential b.p c R = ∑ j : Fin (zeros b).length,
      DyadicRecovery.Charge.weight R (dist c ((zeros b).get j)) := by
  rw [potential,← Multiset.sum_map_toList,← List.sum_ofFn]
  let f := fun z => DyadicRecovery.Charge.weight R (dist c z)
  have eq := congrArg (List.map f) (List.ofFn_get (zeros b))
  rw [List.map_ofFn] at eq
  exact congrArg List.sum eq.symm

theorem shortWork_le (hv : a.Valid g) (hm : m ≤ a.m g+7)
    (b : Pass (a.degree g)) (v : ℕ → ℂ → Sample)
    (paid : ∀ i < m, ∀ c ∈ centers b (i+1), (v (i+1) c).used a g (a.degree g) (i+1))
    (fit : ∀ i < m, ∀ c ∈ centers b (i+1), (v (i+1) c).q ≠ 0 →
      ∃ z, (v (i+1) c).fits (a.degree g) (shift b.p c (radius (i+1)) z)) :
    shortWork a g m b v ≤ 75000 * (probeConstant * (a.degree g * (a.L:ℝ))) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (probes_le hv hm b) (by norm_num))
  rw [shortWork,probes,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum]
  refine sum_le_sum fun c hc => ?_
  have t := single_probe b (i+1) c _ (paid i (mem_range.mp hi) c hc)
    (fit i (mem_range.mp hi) c hc)
  rwa [potential_eq,mul_add,mul_one,mul_sum] at t

end CertifiedRoots.AllRoots.Work
