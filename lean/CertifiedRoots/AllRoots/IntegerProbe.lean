import CertifiedRoots.AllRoots.GridVariation

/-! Integer probe arithmetic over the stored prefix, including the
fast path for the minimum score. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Grid
open Polynomial DyadicRecovery Finset Traversal
variable {d k u i E : ℕ} {r : Row} {sel : Bool}

lemma absent (h : r.poly.natDegree ≤ r.deg) (hi : kept sel r.deg ≤ i) :
    (view sel r.poly).coeff i = 0 := by
  cases sel
  · exact coeff_eq_zero_of_natDegree_lt (h.trans_lt hi)
  · change r.deg ≤ i at hi
    rw [view,ite_eq_left rfl,coeff_derivative,coeff_eq_zero_of_natDegree_lt
      (h.trans_lt (by omega)),zero_mul]

def Row.signal (r : Row) (sel : Bool) (i : ℕ) := ⌊components ((view sel r.poly).coeff i)⌋₊
def Row.total (r : Row) (sel : Bool) := ∑ i ∈ range (kept sel r.deg), r.signal sel i

def Row.growth (r : Row) (sel : Bool) :=
  ∑ i ∈ range (kept sel r.deg), (r.signal sel i-1-((r.err-1) >>> (5*i))) <<< (7*i)

lemma Row.signal_zero (h : r.poly.natDegree ≤ r.deg) (hi : kept sel r.deg ≤ i) :
    r.signal sel i = 0 := by simp [signal,absent h hi,components]

lemma Row.total_eq (h : r.poly.natDegree ≤ r.deg) (hd : r.deg ≤ d) (sel : Bool) (k u : ℕ) :
    r.total sel = (r.sample sel d k u).S d := by
  have le : kept sel r.deg ≤ d+1 := by unfold kept; split <;> omega
  refine sum_subset (range_mono le) ?_
  intro i _ hi
  exact signal_zero h (le_of_not_gt (mt mem_range.mpr hi))

lemma shifted_ceil (h : 1 ≤ E) (i : ℕ) :
    (E+32^i-1)/32^i = 1+((E-1) >>> (5*i)) := by
  rw [Nat.shiftRight_eq_div_pow,pow_mul,show 2^5 = 32 by decide,
    show E+32^i-1 = E-1+32^i by have : 0 ≤ 32^i := Nat.zero_le _; omega,Nat.add_div_right _ (by positivity),add_comm]

lemma Row.growth_eq (h : r.poly.natDegree ≤ r.deg) (hd : r.deg ≤ d) (he : 1 ≤ r.err)
    (sel : Bool) (k u : ℕ) : r.growth sel = (r.sample sel d k u).Z d := by
  have le : kept sel r.deg ≤ d+1 := by unfold kept; split <;> omega
  unfold Work.Sample.Z
  rw [←sum_subset (range_mono le) (by
    intro i _ hi
    have absent : (r.sample sel d k u).c i = 0 := signal_zero h (le_of_not_gt (mt mem_range.mpr hi))
    rw [absent,Nat.zero_sub,mul_zero])]
  unfold growth
  refine sum_congr rfl fun i _ => ?_
  change _ = 128^i * (r.signal sel i - (r.err+32^i-1)/32^i)
  rw [Nat.shiftLeft_eq,pow_mul,show 2^7 = 128 by decide,mul_comm,shifted_ceil he,Nat.sub_sub]

def Row.integerProbe (r : Row) (sel : Bool) (k u : ℕ) : Row :=
  let h := (k+2).size
  if r.deg ≤ 32*(u+8)*(5+h) then r else
    let A := 1+((r.growth sel).size-(r.total sel).size)
    let q := 32*(u+8)*(A+4+h)
    if q < r.deg then
      ⟨prefixRow r.poly q,q,(k+2)*r.err + (r.total sel >>> (2*q-A))+1⟩
    else r

theorem Row.integerProbe_eq (h : r.poly.natDegree ≤ r.deg) (hd : r.deg ≤ d) (he : 1 ≤ r.err)
    (sel : Bool) (k u : ℕ) : r.integerProbe sel k u = r.probe sel d k u := by
  let v := r.sample sel d k u
  have eq : v.q = min r.deg (32*(u+8)*(v.A d+4+(k+2).size)) := sample_q ..
  simp only [integerProbe,probe]
  split
  case isTrue lo =>
    rw [ite_eq_right (not_lt.mpr (sample_short lo).ge)]
  case isFalse =>
    rw [growth_eq h hd he sel k u,total_eq h hd sel k u,Nat.shiftRight_eq_div_pow]
    change (if 32*(u+8)*(v.A d+4+(k+2).size) < r.deg then _ else _) =
      (if v.q < r.deg then _ else _)
    by_cases short : 32*(u+8)*(v.A d+4+(k+2).size) < r.deg
    · rw [ite_eq_left short,ite_eq_left (show v.q < r.deg by omega)]
      have hit : v.q = 32*(u+8)*(v.A d+4+(k+2).size) := by omega
      unfold charge
      rw [hit]
      rfl
    · rw [ite_eq_right short,ite_eq_right (show ¬v.q < r.deg by omega)]

lemma shift_term (B i n : ℕ) :
    (⌊(side B*n)*(1/64)^i/side B⌋:ℝ) = (↑(n >>> (6*i)):ℝ) := by
  rw [Nat.shiftRight_eq_div_pow,pow_mul,show 2^6 = 64 by decide,
    mul_assoc,mul_div_cancel_left₀ _ (side_pos B).ne',one_div_pow,mul_one_div,
    ←Int.cast_natCast (n / 64^i),Int.natCast_ediv]
  have h := Int.floor_div_natCast (n:ℝ) (64^i)
  rw [Int.floor_natCast,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [h]

theorem variation_eq (hr : r.poly.natDegree ≤ r.deg) (hd : r.deg ≤ d) (grid : OnGrid r.poly)
    (B : ℕ) :
    variation B d r = (↑(∑ i ∈ range r.deg, r.signal true i >>> (6*i)):ℝ)*side B := by
  rw [Nat.cast_sum,sum_mul]
  unfold variation
  rw [←sum_subset (range_mono (show r.deg ≤ d+1 by omega)) (by
    intro i _ hi
    have hz : (derivative r.poly).coeff i = 0 :=
      absent (sel:=true) hr (le_of_not_gt (mt mem_range.mpr hi))
    simp [slopeValues,values,hz,components])]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨n,hn⟩ := grid.project true i
  change components ((derivative r.poly).coeff i) = n at hn
  have sig : r.signal true i = n := by
    change ⌊components ((derivative r.poly).coeff i)⌋₊ = n
    rw [hn,Nat.floor_natCast]
  rw [slopeValues,values,Shift.positive_scale (side_pos B).le,hn,shift_term,sig]

end CertifiedRoots.AllRoots.Grid
