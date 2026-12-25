import CertifiedRoots.AllRoots.PairedBlocks

/-! Count the core recovery sweeps, the actual paired nodes, the
coefficient scans, and a linear allowance for reading and writing.
The units are those of the recovery schedule, plus one charge per
pair and per scan visit. -/

noncomputable section
namespace CertifiedRoots.AllRoots.PairedLift
open Polynomial
variable {n s d r : ℕ} {ε : ℝ} {f g : ℂ[X]}

private lemma sq (m : ℕ) : m^2 ≤ 2 * 2^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    by_cases h : m ≤ 2
    · interval_cases m <;> decide
    rw [pow_succ 2 m]
    nlinarith

/-- A stride between T and 2T already pays for both recoveries at full
precision. T is the bit length of the expanded degree. -/
theorem degrees (hn : 0 < n) (eq : n = s*d+r) (hr : r < s)
    (lo : n.size ≤ s) (hi : s ≤ 2*n.size) :
    d*d.size + r*r.size ≤ 9*n := by
  have a : d ≤ n := (Nat.le_mul_of_pos_left d (show 0 < s by omega)).trans (by omega)
  have b : r ≤ n := by omega
  have high : d*d.size ≤ n := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right d ((Nat.size_le_size a).trans lo)).trans (by omega)
  have low : r*r.size ≤ (2*n.size)*n.size :=
    Nat.mul_le_mul (by omega) (Nat.size_le_size b)
  have e := sq n.size
  have lim := Work.size_power hn
  rw [Nat.mul_assoc,←pow_two] at low
  omega

/-- A canonical power of two in the required interval. -/
def level (n : ℕ) := (n.size-1).size

theorem stride (hn : 0 < n) :
    n.size ≤ 2^level n ∧ 2^level n ≤ 2*n.size := by
  unfold level
  have a := Nat.lt_size_self (n.size-1)
  have b := Nat.size_pos.mpr hn
  by_cases h : 0 < n.size - 1
  · have := Work.size_power h
    omega
  · rw [show n.size-1 = 0 by omega]
    simp
    omega

def coreConstant (he : 0 < ε) :=
  75000 * Work.wordConstant * Work.fixed (bits (show 0 < ε/8 by positivity)) 2100

def coreWork (hf : f ≠ 0) (rf : BinaryRow f) (he : 0 < ε) (hu : ε < 1) :=
  measured_words hf rf (show 0 < ε/8 by positivity) (by linarith)

def charge (k : ℕ) (hf : f ≠ 0) (rf : BinaryRow f) (hg : g ≠ 0) (rg : BinaryRow g)
    (he : 0 < ε) (hu : ε < 1) (B : ℕ) (x b : ℕ → ℕ) : ℝ :=
  let n := 2^k*g.natDegree + f.natDegree
  coreWork hf rf he hu + coreWork hg rg he hu +
    (blocks k hf rf hg rg he hu).2 + (MassScan.check n B x b).2 + 4*((n:ℝ)+1)

theorem linear (k : ℕ) (hf : f ≠ 0) (rf : BinaryRow f) (hg : g ≠ 0) (rg : BinaryRow g)
    (he : 0 < ε) (hu : ε < 1) (B : ℕ) (x b : ℕ → ℕ)
    (eq : n = 2^k*g.natDegree + f.natDegree) (hn : 0 < n) (hr : f.natDegree < 2^k)
    (lo : n.size ≤ 2^k) (hi : 2^k ≤ 2*n.size) :
    charge k hf rf hg rg he hu B x b ≤ (9*coreConstant he+7)*((n:ℝ)+1) := by
  have hc : 0 ≤ coreConstant he := by
    have := Work.chart_nonneg
    unfold coreConstant Work.wordConstant Work.sweepConstant Work.fixed
    positivity
  have a : coreWork hf rf he hu ≤ coreConstant he * (f.natDegree*(f.natDegree.size:ℝ)) :=
    Capped.measured_word_bound (show 0 < ε/8 by positivity) (by linarith) hf rf
  have b' : coreWork hg rg he hu ≤ coreConstant he * (g.natDegree*(g.natDegree.size:ℝ)) :=
    Capped.measured_word_bound (show 0 < ε/8 by positivity) (by linarith) hg rg
  have d : (g.natDegree:ℝ)*g.natDegree.size + f.natDegree*f.natDegree.size ≤ 9*(n:ℝ) := by
    exact_mod_cast degrees hn eq hr lo hi
  have v := (blocks_correct k 1 hf rf hg rg he hu hr).2.2
  have e : ((blocks k hf rf hg rg he hu).2:ℝ) ≤ n := by
    exact_mod_cast (show (blocks k hf rf hg rg he hu).2 ≤ n by omega)
  have j : ((MassScan.check n B x b).2:ℝ) ≤ 2*((n:ℝ)+1) := by
    exact_mod_cast MassScan.linear n B x b
  simp only [charge,← eq]
  linarith [mul_le_mul_of_nonneg_left d hc]

end CertifiedRoots.AllRoots.PairedLift
