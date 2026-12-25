import CertifiedRoots.AllRoots.Truncate

/-! Integer translations with one common local floor allowance for
full jumps and intermediate moves. Only full jumps may delete a tail. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Grid
open Polynomial Finset DyadicRecovery DyadicRecovery.Shift DyadicRecovery.Screen Traversal

variable {d l n k m u f i j : ℕ} {sel : Bool} {p w : ℂ[X]} {x : ℂ}

def localUnit (a : Plan.Input) (g : ℕ) : ℕ := 2^(5*a.degree g+2*(extent a g).size+4)

def Room (d l : ℕ) := 2*((d:ℝ)+1)^2*32^d ≤ l

lemma room (a : Plan.Input) (g : ℕ) : Room (a.degree g) (localUnit a g) := by
  have hd : a.degree g+1 ≤ 2^(extent a g).size :=
    lt_of_le_of_lt (le_max_left ..) (Nat.lt_size_self _)
  unfold Room localUnit
  have h : 2*(a.degree g+1)^2*32^a.degree g ≤ 2^(5*a.degree g+2*(extent a g).size+4) := by
    calc
      _ ≤ 2^4*(2^(extent a g).size)^2*(2^5)^a.degree g := by gcongr <;> norm_num
      _ = _ := by rw [←pow_mul,←pow_mul,←pow_add,←pow_add]; congr 1; omega
  exact_mod_cast h

lemma Room.pos (h : Room d l) : 1 ≤ l := by
  have : (0:ℝ) < l := lt_of_lt_of_le (by positivity) h
  exact_mod_cast this

lemma Room.floors (h : Room d l) (hk : k ≤ d+1) :
    ∑ i ∈ range k, (32:ℝ)^i ≤ l := by
  have he : (k:ℝ) ≤ d+1 := by exact_mod_cast hk
  refine le_trans (sum_le_card_nsmul _ _ ((32:ℝ)^d)
    (fun i hi => pow_le_pow_right₀ (by norm_num) (by have := mem_range.mp hi; omega))) ?_
  rw [card_range,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (he.trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) d]))
    (by positivity)).trans h

lemma weight_le (sel : Bool) (hi : i ≤ d) : weight sel i ≤ ((d:ℝ)+1)*32^i := by
  have hit : (i:ℝ) ≤ d := by exact_mod_cast hi
  cases sel
  · exact le_mul_of_one_le_left (by positivity : 0 ≤ (32:ℝ)^i) (by simp)
  · simp only [weight,ite_true,DyadicRecovery.Shift.slope]
    split
    case isTrue e => simp [e]
    rw [←div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) i]) (by positivity)

def Tail (p : ℂ[X]) (d m : ℕ) := ∀ i ≤ d, m < i → components (p.coeff i)*32^i ≤ 1

lemma dist_floor (sel : Bool) (w : ℂ[X]) (h : Room d l) (tail : Tail p d m) :
    dist sel d (floorRow w m) p ≤ dist sel d w p + l := by
  let F := 2*((d:ℝ)+1)*32^d
  have hf : ∑ _ ∈ range (d+1), F ≤ (l:ℝ) := by
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    unfold F
    unfold Room at h
    convert h using 1
    ring
  refine le_trans ?_ (add_le_add le_rfl hf)
  unfold dist DyadicRecovery.Shift.mass
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hid := Nat.le_of_lt_succ (mem_range.mp hi)
  have hw := weight_nonneg sel i
  have high := weight_le sel hid
  have pow : (32:ℝ)^i ≤ 32^d := pow_le_pow_right₀ (by norm_num) hid
  dsimp only
  rw [floorRow,coeff_model]
  split
  · have plus := components_add (w.coeff i-p.coeff i) (floorC (w.coeff i)-w.coeff i)
    rw [show w.coeff i-p.coeff i+(floorC (w.coeff i)-w.coeff i) =
      floorC (w.coeff i)-p.coeff i by abel] at plus
    refine (mul_le_mul_of_nonneg_right (plus.trans (add_le_add le_rfl (floor_close _))) hw).trans ?_
    rw [add_mul]
    apply add_le_add le_rfl
    unfold F
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (high.trans
      (mul_le_mul_of_nonneg_left pow (by positivity))) (by norm_num)
  · rw [zero_sub,show components (-p.coeff i) = components (p.coeff i) by simp [components]]
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (components_nonneg _) hw))
    refine (mul_le_mul_of_nonneg_left high (components_nonneg _)).trans ?_
    rw [mul_left_comm]
    refine (mul_le_of_le_one_right (by positivity) (tail i hid (by omega))).trans ?_
    unfold F
    rw [mul_comm (2:ℝ),mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le
      (by norm_num) (one_le_pow₀ (by norm_num)))

lemma dist_move (sel : Bool) (hp : p.natDegree ≤ d) (hw : w.natDegree ≤ d)
    (hj : 0 < j) (hx : components x ≤ (1-side j)/64) :
    dist sel d (shifted w x (side j)) (shifted p x (side j)) ≤ dist sel d w p := by
  have hs : side j ≤ 1/2 := by
    unfold side
    exact one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num) hj.ne')
  have high : components x ≤ 1/64 := by linarith [side_pos j]
  let a := fun i => w.coeff i-p.coeff i
  refine le_trans (b:=DyadicRecovery.Shift.mass (weight sel) d (jet a d x (side j))) ?_ ?_
  · apply le_of_eq
    unfold dist DyadicRecovery.Shift.mass
    apply sum_congr rfl
    intro i hi
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    dsimp only
    rw [jet_coeff hw _ _ hi',jet_coeff hp _ _ hi']
    simp only [jet,a,sub_mul,sum_sub_distrib]
  · cases sel
    · exact contracting _ _ (side_pos _).le (by norm_num : (0:ℝ) ≤ 32) (by linarith)
    · exact selector _ _ (side_pos _).le hs high

lemma floor_full (hw : w.natDegree ≤ m) (hm : m ≤ d) :
    floorRow w m = floorRow w d := by
  ext i
  simp only [floorRow,coeff_model]
  by_cases e : i ≤ m
  · simp [e,e.trans hm]
  · have hz := coeff_eq_zero_of_natDegree_lt (hw.trans_lt (lt_of_not_ge e))
    simp only [hz,show floorC 0 = 0 by apply Complex.ext <;> simp [floorC],ite_self]

def Row.move (r : Row) (l : ℕ) (x : ℂ) : Row :=
  ⟨floorRow (shifted r.poly x (side 1)) r.deg,r.deg,r.err+l⟩

theorem Row.Valid.move {r : Row} (H : r.Valid sel p d l n k (u+1) f)
    (unit : Room d l) (hx : components x ≤ (1-side 1)/64) :
    (r.move l x).Valid sel (shifted p x (side 1)) d l (n+1) k u f := by
  have hm : r.deg ≤ d := by have := H.width; have := H.length; omega
  have sh := shifted_degree H.stored x (side 1)
  have tail : Tail (shifted p x (side 1)) d d := by intro i hi lt; omega
  have more : r.err ≤ (r.move l x).err := Nat.le_add_right ..
  refine ⟨shifted_degree H.degree ..,Graeffe.model_degree ..,H.width,H.length,floor_grid _ _,
    H.positive.trans more,H.floors.trans (Nat.cast_le.mpr more),?_,
    H.history.child (link_view sel p hx)⟩
  simp only [Row.move,floor_full sh hm,Nat.cast_add]
  exact (dist_floor sel _ unit tail).trans (add_le_add
    ((dist_move sel H.degree (H.stored.trans hm) (by decide) hx).trans H.close) le_rfl)

end CertifiedRoots.AllRoots.Grid
