import CertifiedRoots.AllRoots.Links

/-! A stored row is a polynomial on the integer grid. Selection
controls both the value at the center and the derivative in a single
weighted sum. This prevents charging the old error twice. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Grid
open Polynomial Finset DyadicRecovery DyadicRecovery.Shift Traversal

variable {d m i k E : ℕ} {p w : ℂ[X]} {sel : Bool}

def weight (sel : Bool) (i : ℕ) := if sel then DyadicRecovery.Shift.slope i else (32:ℝ)^i

lemma weight_nonneg (sel : Bool) (i : ℕ) : 0 ≤ weight sel i := by
  cases sel
  · exact pow_nonneg (by norm_num) _
  · exact slope_nonneg i

def dist (sel : Bool) (d : ℕ) (w p : ℂ[X]) :=
  DyadicRecovery.Shift.mass (weight sel) d (fun i => w.coeff i-p.coeff i)

lemma slope_mass (w : ℂ[X]) (d : ℕ) (hw : w.natDegree ≤ d) :
    DyadicRecovery.Shift.mass DyadicRecovery.Shift.slope d w.coeff = components (w.coeff 0) + circle d 32 (derivative w).coeff := by
  unfold circle DyadicRecovery.Shift.mass
  rw [sum_range_succ',sum_range_succ (fun i => components ((derivative w).coeff i)*32^i) d,
    coeff_derivative,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hw (Nat.lt_succ_self d)),
    zero_mul,show components 0 = 0 by simp [components],zero_mul,add_zero,add_comm,
    show DyadicRecovery.Shift.slope 0 = 1 by simp [DyadicRecovery.Shift.slope],mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [coeff_derivative,mul_comm (w.coeff _),←Complex.ofReal_natCast,
    ←Complex.ofReal_one,←Complex.ofReal_add,positive_scale (by positivity)]
  simp only [DyadicRecovery.Shift.slope,Nat.succ_ne_zero,ite_false,Nat.cast_add,Nat.cast_one,pow_succ]
  ring

lemma split_dist (hp : p.natDegree ≤ d) (hw : w.natDegree ≤ d) (sel : Bool) :
    dist sel d w p = (if sel then components (w.coeff 0-p.coeff 0) else 0) +
      circle d 32 (fun i => (view sel w).coeff i-(view sel p).coeff i) := by
  cases sel
  · simp [dist,weight,view,circle,DyadicRecovery.Shift.mass]
  · have h := slope_mass (w-p) d ((natDegree_sub_le ..).trans (max_le hw hp))
    simp only [dist,view,ite_true]
    simpa only [circle,DyadicRecovery.Shift.mass,weight,ite_true,map_sub,coeff_sub] using h

lemma approximate (hp : p.natDegree ≤ d) (hw : w.natDegree ≤ m) (hm : m < k)
    (hk : k ≤ d+1) (close : dist sel d w p ≤ E)
    (floors : ∑ i ∈ range k, (32:ℝ)^i ≤ E) :
    Approx d k (view sel p).coeff (view sel w).coeff E := by
  refine ⟨hk,fun i _ hi => coeff_eq_zero_of_natDegree_lt
    ((view_degree sel hw).trans_lt (hm.trans_le hi)),?_,floors⟩
  rw [split_dist hp (hw.trans (by omega))] at close
  exact (le_add_of_nonneg_left (by split; exact components_nonneg _; exact le_rfl)).trans close

def prefixRow (w : ℂ[X]) (m : ℕ) := model w.coeff m

lemma coeff_model (a : ℕ → ℂ) (m i : ℕ) :
    (model a m).coeff i = if i ≤ m then a i else 0 := by
  split
  · exact Graeffe.model_coeff _ (mem_range.mpr (by omega))
  · exact coeff_eq_zero_of_natDegree_lt ((Graeffe.model_degree ..).trans_lt (by omega))

lemma coeff_prefix (w : ℂ[X]) (m i : ℕ) :
    (prefixRow w m).coeff i = if i ≤ m then w.coeff i else 0 := coeff_model ..

def kept (sel : Bool) (m : ℕ) := if sel then m else m+1

lemma prefix_view (sel : Bool) (w : ℂ[X]) (m i : ℕ) :
    (view sel (prefixRow w m)).coeff i =
      if i < kept sel m then (view sel w).coeff i else 0 := by
  cases sel
  · simp [view,kept,coeff_prefix]
  · simp only [view,ite_true,kept,coeff_derivative,coeff_prefix,Nat.succ_le_iff]
    split <;> simp

def floorC (z : ℂ) : ℂ := ⟨⌊z.re⌋,⌊z.im⌋⟩
def floorRow (w : ℂ[X]) (m : ℕ) := model (fun i => floorC (w.coeff i)) m

lemma floor_close (z : ℂ) : components (floorC z-z) ≤ 2 := by
  have h (t : ℝ) : |(⌊t⌋:ℝ)-t| ≤ 1 := abs_le.mpr
    ⟨by linarith [Int.lt_floor_add_one t],by linarith [Int.floor_le t]⟩
  simp only [components,floorC,Complex.sub_re,Complex.sub_im]
  linarith [h z.re,h z.im]

def OnGrid (w : ℂ[X]) := ∀ i, ∃ n : ℕ, components (w.coeff i) = n

lemma floor_grid (w : ℂ[X]) (m : ℕ) : OnGrid (floorRow w m) := by
  intro i
  rw [floorRow,coeff_model]
  split
  · refine ⟨⌊(w.coeff i).re⌋.natAbs + ⌊(w.coeff i).im⌋.natAbs,?_⟩
    simp only [components,floorC,Nat.cast_add,←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
  · exact ⟨0,by simp [components]⟩

lemma OnGrid.prefix (h : OnGrid w) (m : ℕ) : OnGrid (prefixRow w m) := by
  intro i
  rw [coeff_prefix]
  split
  · exact h _
  · exact ⟨0,by simp [components]⟩

lemma OnGrid.project (h : OnGrid w) (sel : Bool) : OnGrid (view sel w) := by
  cases sel
  · exact h
  intro i
  obtain ⟨n,hn⟩ := h (i+1)
  refine ⟨(i+1)*n,?_⟩
  simp only [view,ite_true,coeff_derivative,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [mul_comm (w.coeff _),←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_add,
    positive_scale (by positivity),hn]

end CertifiedRoots.AllRoots.Grid
