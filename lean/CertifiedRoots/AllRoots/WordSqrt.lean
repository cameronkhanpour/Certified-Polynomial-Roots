import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Size
import Mathlib.Tactic

/-! Exact integer square roots with a short leading-digit table and a
fixed number of Newton steps. The online code contains no call to sqrt.
Take h to be a small fixed fraction of the address width. -/

namespace CertifiedRoots.AllRoots.WordSqrt
variable {N x m H t : ℕ}

def step (N x : ℕ) : ℕ := min x ((x*x+N)/(2*x))
def iterate (N : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => step N (iterate N k x)

def finish (N x : ℕ) : ℕ :=
  let y := step N x
  if N < y*y then y-1 else y

private theorem bounds (hm : m = N.sqrt) (pos : 0 < m) (le : m ≤ x) :
    m ≤ step N x ∧ 2*x*step N x ≤ x*x+N ∧ step N x ≤ x := by
  have h : m*m ≤ N := Nat.le_sqrt.mp hm.le
  have hx : 0 < 2*x := by omega
  refine ⟨le_min le ((Nat.le_div_iff_mul_le hx).mpr ?_), ?_, min_le_left ..⟩
  · nlinarith [sq_nonneg ((x:ℤ)-m)]
  · rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hx).mp (min_le_right ..)

private theorem contract (hm : m = N.sqrt) (pos : 0 < m) (le : m ≤ x)
    (bad : m+2 < step N x) : m * (step N x - m) ≤ (x-m)^2 := by
  obtain ⟨_,a,_⟩ := bounds hm pos le
  have b : N ≤ m*m+m+m := hm.symm ▸ Nat.sqrt_le_add N
  have u := Nat.sub_add_cancel le
  have v := Nat.sub_add_cancel (show m ≤ step N x by omega)
  have key : 2*x*(step N x-m) ≤ (x-m)^2 + 2*m := by
    nlinarith [congrArg (fun i => i*i) u, congrArg (fun i => (2*x)*i) v,
      congrArg (fun i => 2*m*i) u]
  nlinarith [Nat.mul_le_mul_right (step N x-m) le,
    Nat.mul_le_mul_left m (show 2 ≤ step N x-m by omega)]

private lemma stages (hm : m = N.sqrt) (pos : 0 < m) (le : m ≤ x)
    (seed : H*(x-m) ≤ m) (k : ℕ) :
    let y := iterate N k x
    m ≤ y ∧ (y ≤ m+2 ∨ H^(2^k)*(y-m) ≤ m) := by
  induction k with
  | zero => exact ⟨le,Or.inr (by simpa [iterate])⟩
  | succ k ih =>
    let y := iterate N k x
    have hy : m ≤ y := ih.1
    obtain ⟨lo,_,hi⟩ := bounds hm pos hy
    refine ⟨lo,?_⟩
    by_cases h : step N y ≤ m+2
    · exact Or.inl h
    right
    have old := ih.2.resolve_left (show ¬y ≤ m+2 by omega)
    have b := contract hm pos hy (not_le.mp h)
    change H^(2^(k+1))*(step N y-m) ≤ m
    rw [pow_succ 2 k,pow_mul]
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_left_comm]
    refine (Nat.mul_le_mul_left _ b).trans ?_
    rw [←mul_pow]
    simpa [pow_two] using Nat.pow_le_pow_left old 2

theorem exact_from_seed (hm : m = N.sqrt) (pos : 0 < m) (le : m ≤ x)
    (seed : H*(x-m) ≤ m) (enough : m < H^(2^t)) :
    finish N (iterate N t x) = m := by
  let y := iterate N t x
  obtain ⟨hy,h⟩ := stages hm pos le seed t
  have near : y ≤ m+2 := h.elim id fun e => by
    by_contra bad
    exact enough.not_ge ((Nat.le_mul_of_pos_right _
      (show 0 < y-m by omega)).trans e)
  obtain ⟨a,b,c⟩ := bounds (x:=y) hm pos hy
  have close : step N y ≤ m+1 := by
    by_contra bad
    have eq : y = m+2 := by omega
    have b' : N ≤ m*m+m+m := hm.symm ▸ Nat.sqrt_le_add N
    have same : step N y = y := by omega
    rw [same,eq] at b
    nlinarith
  change finish N y = m
  unfold finish
  dsimp only
  split
  · rename_i hlt
    have := Nat.sqrt_lt.mpr hlt
    omega
  · rename_i hge
    have := Nat.le_sqrt.mpr (not_lt.mp hge)
    omega

/-- Use the leading 2h+1 or 2h+2 bits for a scaled upper estimate. -/
def lookupRoot (table : ℕ → ℕ) (h t N : ℕ) : ℕ :=
  if N < 2^(2*h+2) then table N
  else
    let a := (N.size-(2*h+1))/2
    let D := 2^a
    let seed := table (N / D^2)
    finish N (iterate N t ((seed+1)*D))

theorem lookup_correct (table : ℕ → ℕ) (h t N : ℕ)
    (correct : ∀ j < 2^(2*h+2), table j = Nat.sqrt j)
    (width : N.size ≤ 2*h * 2^t) : lookupRoot table h t N = N.sqrt := by
  unfold lookupRoot
  split
  · apply correct
    assumption
  rename_i large
  let a := (N.size-(2*h+1))/2
  let D := 2^a
  let u := N / D^2
  have pos : 0 < D := by unfold D; positivity
  have bits : 2*h+2 < N.size := Nat.lt_size.mpr (not_lt.mp large)
  have upper : u < 2^(2*h+2) := by
    apply (Nat.div_lt_iff_lt_mul (show 0 < D^2 by positivity)).mpr
    unfold D
    rw [← pow_mul,← pow_add]
    exact (Nat.lt_size_self N).trans_le (Nat.pow_le_pow_right (by decide) (by unfold a; omega))
  have lower : 2^h ≤ u.sqrt := by
    apply Nat.le_sqrt'.mpr
    apply (Nat.le_div_iff_mul_le (show 0 < D^2 by positivity)).mpr
    unfold D
    rw [←pow_mul,←pow_mul,←pow_add]
    exact Nat.lt_size.mp (by unfold a; omega)
  have lo : u.sqrt*D ≤ N.sqrt := by
    rw [Nat.le_sqrt',mul_pow]
    exact (Nat.mul_le_mul_right _ (Nat.sqrt_le' u)).trans (Nat.div_mul_le_self ..)
  have hi : N.sqrt < (u.sqrt+1)*D := by
    rw [Nat.sqrt_lt',mul_pow]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_sqrt' u)
  have gap : (2^h)*((u.sqrt+1)*D-N.sqrt) ≤ N.sqrt := by
    rw [add_mul,one_mul]
    exact (Nat.mul_le_mul lower (show u.sqrt*D+D-N.sqrt ≤ D by omega)).trans lo
  have enough : N.sqrt < (2^h)^(2^t) := by
    rw [Nat.sqrt_lt',← pow_mul,← pow_mul]
    exact (Nat.lt_size_self N).trans_le (Nat.pow_le_pow_right (by decide)
      (width.trans_eq (by ring)))
  change finish N (iterate N t ((table u+1)*D)) = _
  rw [correct u upper]
  exact exact_from_seed rfl
    ((Nat.mul_pos (lt_of_lt_of_le (by positivity) lower) pos).trans_le lo) hi.le gap enough

end CertifiedRoots.AllRoots.WordSqrt
