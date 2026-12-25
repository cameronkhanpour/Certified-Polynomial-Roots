import CertifiedRoots.AllRoots.Complete
import CertifiedRoots.AllRoots.Orbits
import CertifiedRoots.AllRoots.MassScan

/-! Deterministic lifting through X ↦ X². A rounded square root is
paired with its exact negative. Their product is an exact substitution
of a perturbed linear factor. The disk estimate is applied to the
squares before substitution, so no branch matching is required. -/

noncomputable section
namespace CertifiedRoots.AllRoots.PairedLift
open Polynomial DyadicRecovery.Conversion Traversal FastStage2

variable {n k : ℕ} {p q : ℂ[X]} {ε : ℝ} {c : ℂ}

def root (y : ℂ) := y ^ ((2:ℂ)⁻¹)

theorem square (y : ℂ) : root y ^ 2 = y :=
  Complex.cpow_ofNat_inv_pow y 2

/-- Round the principal square root downward in both coordinates.
Zero uses an exact zero pair. -/
def pick (m : ℕ) (ε : ℝ) (y : ℂ) : ℂ :=
  let w := root y
  let d := min (1/2) (Orbit.quantum m ε * ‖w‖ / 2)
  if h : 0 < d then down (side (bits h)) w else 0

lemma encoded (m : ℕ) (ε : ℝ) (y : ℂ) : Dyadic (pick m ε y) := by
  simp only [pick]
  split
  · exact down_dyadic ..
  · exact zero_dyadic

lemma residual (m : ℕ) (he : 0 < ε) (hu : ε ≤ 1) (y : ℂ) :
    ‖pick m ε y ^ 2 - y‖ ≤ 8 * Orbit.quantum m ε * ‖y‖ := by
  let w := root y
  let a := pick m ε y
  let d := Orbit.quantum m ε
  have hd : 0 < d := by unfold d Orbit.quantum; positivity
  have du : d ≤ 1 := by
    have h1 : (1:ℝ) ≤ 2^(Orbit.extra m) := one_le_pow₀ (by norm_num)
    unfold d Orbit.quantum
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have near : ‖a-w‖ ≤ d * ‖w‖ := by
    unfold a pick
    dsimp only
    split
    · rename_i h
      have b := (bits_spec h (lt_of_le_of_lt (min_le_left ..) (by norm_num))).2.1
      refine (floor_error (show 0 < side (bits h) by unfold side; positivity) w).trans ?_
      unfold side
      exact (mul_le_mul_of_nonneg_left (b.trans (min_le_right ..))
        (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by unfold d w; ring)
    · rename_i h
      have hz : w = 0 := by
        by_contra hn
        exact h (lt_min (by norm_num) (div_pos (mul_pos hd (norm_pos_iff.mpr hn)) (by norm_num)))
      simp [hz]
  have big : ‖a+w‖ ≤ 3 * ‖w‖ := by
    have e := near.trans (mul_le_of_le_one_left (norm_nonneg _) du)
    linarith [norm_le_norm_sub_add a w, norm_add_le a w]
  have eq : w^2 = y := square y
  change ‖a^2-y‖ ≤ 8*d*‖y‖
  rw [← eq, sq_sub_sq, norm_mul,norm_pow]
  refine (mul_le_mul big near (norm_nonneg _) (by positivity)).trans ?_
  nlinarith [mul_nonneg hd.le (sq_nonneg ‖w‖)]

def pairs (f : ℂ → ℂ) (ys : List ℂ) :=
  ys.flatMap fun y => [f y, -f y]

lemma length_pairs (f : ℂ → ℂ) (ys : List ℂ) :
    (pairs f ys).length = 2 * ys.length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [pairs,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *
    omega

lemma product_pairs (f : ℂ → ℂ) (ys : List ℂ) :
    product c (pairs f ys) =
      expand ℂ 2 (product c (ys.map fun y => f y ^ 2)) := by
  have cons (z : ℂ) (zs : List ℂ) :
      product c (z::zs) = (X-C z)*product c zs := by
    simp [product,mul_left_comm]
  induction ys with
  | nil => simp [pairs,product]
  | cons y ys ih =>
    change product c (f y :: -f y :: pairs f ys) =
      expand ℂ 2 (product c (f y ^ 2 :: ys.map fun z => f z ^ 2))
    rw [cons,cons,cons,ih,map_mul,map_sub,expand_X,expand_C,map_pow,map_neg]
    ring

lemma same (n : ℕ) (p : ℂ[X]) : Stable n p p 0 := by
  intro R hr t ht
  simp [excess,DyadicRecovery.Rows.wt]

lemma lift_stable (h : Stable n p q ε) (he : 0 ≤ ε) (hp : p.natDegree ≤ n)
    (hq : q.natDegree ≤ n) :
    Stable (2*n) (expand ℂ 2 p) (expand ℂ 2 q) ε := by
  simpa using (same 0 1).tensor h le_rfl he (s:=2) (by decide)
    (by simp) (by simp) hp hq

theorem paired (he : 0 < ε) (hu : ε ≤ 1) (hc : c ≠ 0) (ys : List ℂ) :
    Stable (2*ys.length) (expand ℂ 2 (product c ys))
      (product c (pairs (pick ys.length ε) ys)) (ε/64) := by
  let f := fun y => pick ys.length ε y ^ 2
  have h := Orbit.displace he.le hu c ys.get (fun i => f (ys.get i))
    (fun i => residual _ he hu _)
  rw [← as_list,← as_list,List.ofFn_get] at h
  have eq : (List.ofFn fun i => f (ys.get i)) = ys.map f := by
    simp
  rw [eq] at h
  rw [product_pairs]
  exact lift_stable h (by positivity) (product_spec hc ys).2.1.le
    ((product_spec hc (ys.map f)).2.1.trans (List.length_map f)).le

/-- Count one pair generation per input point at each level. -/
def grow : ℕ → ℝ → List ℂ → List ℂ × ℕ
  | 0, _, ys => (ys, 0)
  | j+1, u, ys =>
    let (zs, cost) := grow j (u/2) ys
    let m := zs.length
    (pairs (pick m u) zs, cost + m)

lemma length_grow (k : ℕ) (ε : ℝ) (ys : List ℂ) :
    (grow k ε ys).1.length = 2^k * ys.length := by
  induction k generalizing ε with
  | zero => simp [grow]
  | succ j ih => simp [grow,length_pairs,ih,pow_succ',Nat.mul_assoc]

theorem work (k : ℕ) (ε : ℝ) (ys : List ℂ) :
    (grow k ε ys).2 + ys.length = (grow k ε ys).1.length := by
  induction k generalizing ε with
  | zero => simp [grow]
  | succ k ih =>
    simp only [grow,length_pairs]
    specialize ih (ε/2)
    omega

theorem dyadic (k : ℕ) (ε : ℝ) (ys : List ℂ) (h : ∀ y ∈ ys, Dyadic y) :
    ∀ z ∈ (grow k ε ys).1, Dyadic z := by
  cases k with
  | zero => exact h
  | succ k =>
    intro z hz
    simp only [grow,pairs,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at hz
    obtain ⟨y,_,rfl|rfl⟩ := hz
    · exact encoded ..
    · obtain ⟨e,a,b,eq⟩ := encoded (grow k (ε/2) ys).1.length ε y
      exact ⟨e,-a,-b,by rw [mul_neg,eq]; push_cast; ring⟩

/-- Arbitrary lists, including zeros and coincident roots. This compares
the final product to the exact lift of the initial product. -/
theorem all_scales (k : ℕ) (ys : List ℂ) (he : 0 < ε) (hu : ε ≤ 1) (hc : c ≠ 0) :
    Stable (2^k * ys.length) (expand ℂ (2^k) (product c ys))
      (product c (grow k ε ys).1) (ε/8) := by
  induction k generalizing ε with
  | zero =>
    rw [pow_zero,one_mul,expand_one]
    exact (same _ _).relax (by positivity)
  | succ k ih =>
    let zs := (grow k (ε/2) ys).1
    have len : zs.length = 2^k * ys.length := length_grow ..
    have h := ih (ε:=ε/2) (by positivity) (by linarith)
    have a := lift_stable h (by positivity)
      (by rw [natDegree_expand,(product_spec hc ys).2.1,Nat.mul_comm])
      ((product_spec hc zs).2.1.trans len).le
    have b := paired he hu hc zs
    conv at b => arg 1; rw [len]
    rw [expand_expand] at a
    rw [pow_succ',Nat.mul_assoc]
    simp only [grow]
    exact (a.chain b (by positivity) (by positivity)).relax (by nlinarith)

/-- Substitution by any positive stride preserves the budget of the core. -/
lemma expand_stable {s : ℕ} (hs : 0 < s) (h : Stable n p q ε)
    (he : 0 ≤ ε) (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    Stable (s*n) (expand ℂ s p) (expand ℂ s q) ε := by
  simpa using (same 0 1).tensor h le_rfl he hs (by simp) (by simp) hp hq

/-- Solve an arbitrary binary64 core once, then generate the entire list
for its power-of-two substitution. There are no supplied root locations,
separation bounds, successful checks or random bits. -/
def solve (k : ℕ) (hp : p ≠ 0) (row : BinaryRow p) (he : 0 < ε) (hu : ε < 1) :=
  let ys := AllRoots.run hp row (show 0 < ε/8 by positivity) (by linarith) []
  grow k ε ys

theorem solve_correct (k : ℕ) (hp : p ≠ 0) (row : BinaryRow p) (he : 0 < ε) (hu : ε < 1) :
    let ans := solve k hp row he hu
    (∀ z ∈ ans.1, Dyadic z) ∧
      Correct (2^k * p.natDegree) (expand ℂ (2^k) p) (ε/2) ans.1 ∧
      ans.2 + p.natDegree = 2^k * p.natDegree := by
  let ys := AllRoots.run hp row (show 0 < ε/8 by positivity) (by linarith) []
  obtain ⟨enc,ok,deg,_⟩ := recovery_correct hp row (show 0 < ε/8 by positivity) (by linarith)
  have len : ys.length = p.natDegree := ok.length
  have h : Stable p.natDegree p (product p.leadingCoeff ys) (ε/8) := ok.uniform
  have hs : 0 < 2^k := by positivity
  have a := expand_stable hs h (by positivity) le_rfl deg.le
  have b := all_scales k ys he hu.le (leadingCoeff_ne_zero.mpr hp)
  rw [len] at b
  refine ⟨dyadic k ε ys enc, correct ?_ (by positivity) ?_, ?_⟩
  · exact (length_grow k ε ys).trans (by rw [len])
  · rw [coeff_expand_mul' hs,coeff_natDegree]
    exact (a.chain b (by positivity) (by positivity)).relax (by nlinarith)
  · have e := (work k ε ys).trans (length_grow k ε ys)
    rw [len] at e
    exact e

end CertifiedRoots.AllRoots.PairedLift
