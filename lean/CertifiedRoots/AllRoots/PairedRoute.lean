import CertifiedRoots.AllRoots.PairedCost

/-! Extract both cores from the input row. The decision uses only the
cross products of input coefficients, before either root solve. -/
noncomputable section
namespace CertifiedRoots.AllRoots.PairedLift.Route
open Polynomial Finset

def width (n : ℕ) := 2^level n
def rem (n : ℕ) := n % width n
def count (n : ℕ) := n / width n
def cut (v : ℕ → ℂ) (d : ℕ) : ℂ[X] := ∑ i ∈ range (d+1), C (v i)*X^i
def low (p : ℂ[X]) := cut p.coeff (rem p.natDegree)
def high (p : ℂ[X]) :=
  let n := p.natDegree
  cut (fun i => p.coeff (width n*i+rem n)) (count n)
def pivot (p : ℂ[X]) := p.coeff (rem p.natDegree)
def grid (p : ℂ[X]) := expand ℂ (width p.natDegree) (high p) * low p
def model (p : ℂ[X]) := C (pivot p)⁻¹ * grid p

lemma width_pos (n : ℕ) : 0 < width n := by unfold width; positivity
lemma smaller (n : ℕ) : rem n < width n := Nat.mod_lt _ (width_pos _)
lemma split (n : ℕ) : width n * count n + rem n = n := Nat.div_add_mod ..

variable {p : ℂ[X]} {ε : ℝ}

lemma coeff_cut (v : ℕ → ℂ) {d j : ℕ} (hj : j ≤ d) :
    (cut v d).coeff j = v j := by
  simp [cut,coeff_C_mul,coeff_X_pow,Nat.lt_succ_of_le hj]

private lemma cut_spec (row : BinaryRow p) (u : ℕ → ℕ) (d : ℕ)
    (inside : ∀ i ≤ d, u i ≤ p.natDegree) (nz : p.coeff (u d) ≠ 0) :
    let a := cut (fun i => p.coeff (u i)) d
    a ≠ 0 ∧ BinaryRow a ∧ a.natDegree = d := by
  let a := cut (fun i => p.coeff (u i)) d
  have endpt : a.coeff d ≠ 0 := by unfold a; rw [coeff_cut _ le_rfl]; exact nz
  have deg : a.natDegree = d := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_) (le_natDegree_of_ne_zero endpt)
    intro j hj
    simp [a,cut,coeff_C_mul,coeff_X_pow,Nat.not_lt.mpr (show d+1 ≤ j by omega)]
  refine ⟨fun h => endpt (by change a = 0 at h; rw [h,coeff_zero]), ?_, deg⟩
  intro i hi
  have bound := hi.trans_eq deg
  rw [coeff_cut _ bound]
  exact row _ (inside i bound)

lemma low_spec (row : BinaryRow p) (nz : pivot p ≠ 0) :
    low p ≠ 0 ∧ BinaryRow (low p) ∧ (low p).natDegree = rem p.natDegree := by
  exact cut_spec row id _ (fun i hi => hi.trans (Nat.mod_le ..)) nz

lemma high_spec (row : BinaryRow p) (hp : p ≠ 0) :
    high p ≠ 0 ∧ BinaryRow (high p) ∧ (high p).natDegree = count p.natDegree := by
  let n := p.natDegree
  exact cut_spec row (fun j => width n*j+rem n) (count n)
    (fun i hi => (Nat.add_le_add (Nat.mul_le_mul_left _ hi) le_rfl).trans_eq (split n))
    (by dsimp; rw [split,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hp)

lemma leader (nz : pivot p ≠ 0) (row : BinaryRow p) :
    (model p).coeff p.natDegree = p.coeff p.natDegree := by
  let n := p.natDegree
  have lo : (low p).coeff (rem n) = pivot p := coeff_cut _ le_rfl
  have hi : (high p).coeff (count n) = p.coeff n := by
    unfold high
    dsimp only
    rw [coeff_cut _ le_rfl,split]
  have slot := DyadicRecovery.LiftBlocks.one_slot (width_pos n)
    ((low_spec row nz).2.2.trans_lt (smaller n)) (high p) (count n) _ (smaller n)
  rw [split,lo,hi] at slot
  rw [model,coeff_C_mul,grid,slot,mul_comm (p.coeff n),inv_mul_cancel_left₀ nz]

/- A common scale cancels in the proof. The particular scale clears
the denominators of products of two binary64 coefficients. -/
def scale : ℝ := ((2^2148:ℕ):ℝ)
def raw (p : ℂ[X]) (i : ℕ) :=
  let z := pivot p * p.coeff i
  ⌊scale * max |z.re| |z.im|⌋₊
def debit (p : ℂ[X]) (ε : ℝ) (i : ℕ) :=
  let z := (grid p).coeff i - pivot p * p.coeff i
  ⌈(scale * (|z.re|+|z.im|)) / (ε/4)⌉₊
def cap (p : ℂ[X]) (ε : ℝ) :=
  max 1 ((range (p.natDegree+1)).sup fun i =>
    if raw p i < debit p ε i then debit p ε i else 0)
def credit (p : ℂ[X]) (ε : ℝ) (i : ℕ) :=
  if cap p ε ≤ raw p i then raw p i else 0
def screen (p : ℂ[X]) (ε : ℝ) :=
  MassScan.check p.natDegree (cap p ε) (credit p ε) (debit p ε)

lemma screen_sound (nz : pivot p ≠ 0) (he : 0 < ε)
    (ok : (screen p ε).1 = true) : Stable p.natDegree p (model p) (ε/4) := by
  have hp := norm_pos_iff.mpr nz
  have hs : 0 < scale := by unfold scale; positivity
  let u := ε/4 / (scale*‖pivot p‖)
  have h4 : 0 < ε/4 := by positivity
  have hv : 0 < u := div_pos h4 (mul_pos hs hp)
  have hb : 0 < cap p ε := by
    unfold cap
    exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  refine MassScan.sound (x:=credit p ε) (b:=debit p ε) (B:=cap p ε)
    (u:=u) (p:=p) (q:=model p) (ε:=ε/4) (n:=p.natDegree) hv hb ?_ ?_ ok
  · intro i _
    let z := pivot p * p.coeff i
    have l : (credit p ε i:ℝ) ≤ scale * ‖z‖ := by
      have a := (abs_nonneg z.re).trans (le_max_left |z.re| |z.im|)
      have b : (raw p i:ℝ) ≤ scale * ‖z‖ :=
        (Nat.floor_le (mul_nonneg hs.le a)).trans
          (mul_le_mul_of_nonneg_left (max_le (Complex.abs_re_le_norm z)
            (Complex.abs_im_le_norm z)) hs.le)
      unfold credit
      split
      · exact b
      · simp; positivity
    rw [show ‖z‖ = _ from norm_mul (pivot p) (p.coeff i)] at l
    unfold u
    refine (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ ε/4/(scale*‖pivot p‖))).trans_eq ?_
    field_simp
  · intro i _
    let z := (grid p).coeff i - pivot p * p.coeff i
    have eq : pivot p * (model p-p).coeff i = z := by
      rw [coeff_sub,model,coeff_C_mul,mul_sub,mul_inv_cancel_left₀ nz]
    have le : scale * ‖z‖ ≤ ↑(debit p ε i) * (ε/4) :=
      (mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im z) hs.le).trans
        ((div_le_iff₀ (by positivity : 0 < ε/4)).mp (Nat.le_ceil _))
    rw [←eq,norm_mul] at le
    unfold u
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [le]

private lemma clear (x : ℕ → ℕ) (k i c v : ℕ) :
    MassScan.run x (fun _ => 0) 1 k i c v = (true, v+k) := by
  induction k generalizing i c v with
  | zero => simp [MassScan.run]
  | succ k ih =>
    have h : x i = 0 ∨ 1 ≤ x i := by omega
    rw [MassScan.run, ite_eq_left ⟨h, Or.inl (by decide), Nat.zero_le _⟩, ih]
    congr 1
    omega

/-- Cross products that agree exactly always pass, including interiors
with zero coefficients and very long gaps. -/
theorem exact_pass (exact_row : grid p = C (pivot p)*p) (ε : ℝ) :
    (screen p ε).1 = true := by
  have z : debit p ε = fun _ => 0 := by
    funext i
    simp [debit,exact_row,coeff_C_mul]
  have c : cap p ε = 1 := by
    simp [cap,z]
  simp only [screen,MassScan.check,z,c,clear,ite_true]

variable (hp : p ≠ 0) (row : BinaryRow p) (nz : pivot p ≠ 0)
    (he : 0 < ε) (hu : ε < 1)

def output := blocks (level p.natDegree)
  (low_spec row nz).1 (low_spec row nz).2.1
  (high_spec row hp).1 (high_spec row hp).2.1 he hu

def words := charge (level p.natDegree)
  (low_spec row nz).1 (low_spec row nz).2.1
  (high_spec row hp).1 (high_spec row hp).2.1 he hu
  (cap p ε) (credit p ε) (debit p ε)

/-- From a binary64 input passing an input-only decision to the dyadic
root list, the full all-scale specification and the linear schedule charge.
The extracted cores, root counts and individual error bounds are internal. -/
theorem certified (hn : 0 < p.natDegree) (ok : (screen p ε).1 = true) :
    let zs := (output hp row nz he hu).1
    (∀ w ∈ zs, Dyadic w) ∧ Correct p.natDegree p ε zs ∧
      (product p.leadingCoeff zs).roots = (zs : Multiset ℂ) ∧
      words hp row nz he hu ≤ (9*coreConstant he+7)*((p.natDegree:ℝ)+1) := by
  have lo := low_spec row nz
  have hi := high_spec row hp
  have hr : (low p).natDegree < 2^level p.natDegree := lo.2.2.trans_lt (smaller _)
  have eq : 2^level p.natDegree * (high p).natDegree + (low p).natDegree = p.natDegree := by
    rw [lo.2.2,hi.2.2]
    exact split _
  have solved := blocks_correct (level p.natDegree) (pivot p)⁻¹ lo.1 lo.2.1 hi.1 hi.2.1 he hu hr
  have m := solved.2.1
  rw [eq] at m
  have a := screen_sound nz he ok
  have h : Correct p.natDegree (model p) (ε/2) (output hp row nz he hu).1 := m
  refine ⟨solved.1,AllRoots.correct h.length he ?_,
    (product_spec (leadingCoeff_ne_zero.mpr hp) _).2.2,?_⟩
  · rw [← leader nz row]
    exact (a.chain h.uniform (by positivity) (by positivity)).relax (by nlinarith)
  · exact linear _ lo.1 lo.2.1 hi.1 hi.2.1 he hu _ _ _ eq.symm hn hr
      (stride hn).1 (stride hn).2

end CertifiedRoots.AllRoots.PairedLift.Route
