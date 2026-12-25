import CertifiedRoots.DyadicRecovery.Plan

/-! Cost of the positive-order weight loop at the boundary.
The bound applies to the actual early degree cut, including the
ratio guard. The other conjunct of that cut can only retain more rows. -/
namespace CertifiedRoots.AllRoots
open Finset DyadicRecovery.Plan

def updates (n d : ℕ) := ∑ k ∈ range n, min (k+1) d

theorem count {n d : ℕ} (hd : d ≤ n) :
    2*updates n d + d*(d-1) = 2*n*d := by
  have left : ∑ k ∈ range d, min (k+1) d = (∑ k ∈ range d, k) + d := by
    rw [sum_congr rfl (show ∀ k ∈ range d, min (k+1) d = k+1 from
      fun k hk => min_eq_left (mem_range.mp hk)),sum_add_distrib,sum_const,
      card_range,smul_eq_mul,mul_one]
  have right : ∑ k ∈ range (n-d), min (d+k+1) d = (n-d)*d := by
    rw [sum_congr rfl (show ∀ k ∈ range (n-d), min (d+k+1) d = d from
      fun _ _ => min_eq_right (by omega)),sum_const,card_range,smul_eq_mul]
  unfold updates
  conv_lhs => enter [1,2,1]; rw [← Nat.add_sub_of_le hd]
  rw [sum_range_add,left,right]
  have h := sum_range_id_mul_two d
  cases d with
  | zero => simp
  | succ d =>
    rw [Nat.succ_sub_one] at h ⊢
    nlinarith [congrArg (fun j => j * (d+1)) (Nat.add_sub_of_le hd)]

def boundary (n L : ℕ) := 2^max 1 ((n-1)/L).size

theorem width {n L : ℕ} (hl : 1 ≤ L) (hn : 2*L < n) :
    boundary n L * L < 2*n := by
  have div : 1 ≤ (n-1)/L := (Nat.le_div_iff_mul_le hl).mpr (by omega)
  have pos : 1 ≤ ((n-1)/L).size := Nat.lt_size.mpr (by norm_num; omega)
  have half : 2^(((n-1)/L).size-1) ≤ (n-1)/L := Nat.lt_size.mp (by omega)
  have le := (Nat.le_div_iff_mul_le hl).mp half
  unfold boundary
  rw [max_eq_right pos]
  conv_lhs => enter [1,2]; rw [← Nat.sub_add_cancel pos]
  rw [pow_succ,mul_comm _ 2,mul_assoc]
  omega

/-- The second disjunct describes the j-th tail test in limits.
The implementation also checks that the rounded-up tail is at most one. -/
def Cut (n S cap d : ℕ) := d ≤ cap ∧
  (d = cap ∨ ∃ j, 1 ≤ j ∧ j ≤ cap ∧ d = max 1 (j-1) ∧
    4*(n-j+1) ≤ 3*S*j)

theorem tight {a : Input} {g d : ℕ} (h : a.Valid g) (span : a.span = a.L)
    (hn : 29*a.L < a.n)
    (hc : Cut a.n (boundary a.n a.L)
      (min (a.degree g) ((6*(a.G g+a.τ+a.n.size+2*((a.n+boundary a.n a.L-1)/
        boundary a.n a.L)+12)+6)/7)) d) :
    a.n*a.L ≤ 10*updates a.n d ∧ updates a.n d ≤ 29*(a.n*a.L) := by
  have hl := a.length_bound
  have deg := h.short
  have large := h.truncation
  rw [span] at large
  obtain ⟨hd,early⟩ := hc
  have hd' : d ≤ 29*a.L := by omega
  have lo : a.L ≤ 5*d := by
    rcases early with eq | ⟨j,hj,_,eq,guard⟩
    · have growth : a.L ≤ a.G g := by
        unfold Input.G Input.m Input.J Input.high Input.L
        omega
      omega
    by_contra! bad
    let S := boundary a.n a.L
    have thick : S*a.L < 2*a.n := width (by omega) (by omega)
    have ps : 0 < S := by unfold S boundary; positivity
    have big : 2*a.n ≤ 3*S*j := by unfold S; omega
    have lt : a.L < 3*j := by
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le S)
      nlinarith
    omega
  have eq := count (n:=a.n) (d:=d) (by omega)
  have sq := Nat.mul_le_mul_left d (show d-1 ≤ a.n by omega)
  constructor
  · nlinarith [Nat.mul_le_mul_left a.n lo]
  · nlinarith [Nat.mul_le_mul_left a.n hd']

/-- Remaining iterations, current order and rounded-up tail. -/
def trim (n S cap : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => cap
  | left+1, j, tail =>
    let num := 2*(n-j+1)
    let den := 3*S*j
    let next := (tail*num+den-1)/den
    if next ≤ 1 ∧ 2*num ≤ den then max 1 (j-1)
    else trim n S cap left (j+1) next

theorem trim_cut {n S cap left j : ℕ} (lo : 1 ≤ j) (len : j+left = cap+1) (tail : ℕ) :
    Cut n S cap (trim n S cap left j tail) := by
  induction left generalizing j tail with
  | zero => exact ⟨le_rfl,Or.inl rfl⟩
  | succ i ih =>
    rw [trim]
    split
    · rename_i h
      exact ⟨by omega,Or.inr ⟨j,lo,by omega,rfl,by omega⟩⟩
    · exact ih (by omega) (by omega) _

def boundaryDegree (a : Input) (g : ℕ) :=
  let S := boundary a.n a.L
  let base := a.G g + a.τ + a.n.size
  let growth := (a.n+S-1)/S
  let cap := min (a.degree g) ((6*(base+2*growth+12)+6)/7)
  trim a.n S cap cap 1 (2^(base+14))

/-- Proposition 4.3. For `n > 29 L` the number of positive-order
updates on the boundary ring lies between `n L / 10` and `29 n L`,
regardless of when the tail test succeeds. -/
theorem boundary_work {a : Input} {g : ℕ} (h : a.Valid g) (span : a.span = a.L)
    (hn : 29*a.L < a.n) :
    a.n*a.L ≤ 10*updates a.n (boundaryDegree a g) ∧
      updates a.n (boundaryDegree a g) ≤ 29*(a.n*a.L) :=
  tight h span hn (trim_cut le_rfl (Nat.add_comm 1 _) _)

end CertifiedRoots.AllRoots
