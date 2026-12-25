import CertifiedRoots.AllRoots.Driver
import CertifiedRoots.DyadicRecovery.PackedCheck
import CertifiedRoots.DyadicRecovery.Convert

/-! A complete rounded product check. The tree shape and the
binary precision at every node can be chosen independently. -/
noncomputable section
namespace CertifiedRoots.AllRoots.ProductTree
open Polynomial DyadicRecovery DyadicRecovery.Packed DyadicRecovery.Conversion

inductive Tree where
  | point (z : ℂ) (encoded : Dyadic z) (bits : ℕ)
  | join (a b : Tree) (bits : ℕ)

def unit (k : ℕ) := 1/(2:ℝ)^k
lemma positive (k : ℕ) : 0 < unit k := by unfold unit; positivity

def points : Tree → List ℂ
  | .point z _ _ => [z]
  | .join a b _ => points a ++ points b

def row : Tree → ℕ → ℂ
  | .point z _ k => leaf (down (unit k) z)
  | .join a b k => fun i =>
    down (unit k) (conv (row a) (row b) (points a).length (points b).length i)

def error : Tree → ℝ
  | .point _ _ k => 2*unit k
  | .join a b k =>
    let n := (points a).length
    let m := (points b).length
    mass (row a) n * error b + mass (row b) m * error a +
      (((n+m)/2:ℕ)+1:ℝ)*(error a*error b) + 2*unit k

lemma coordinate (x : ℝ) (k : ℕ) : |x-unit k * ⌊x/unit k⌋| ≤ unit k := by
  have hu := positive k
  have ha := (le_div_iff₀ hu).mp (Int.floor_le (x/unit k))
  have hb := (div_lt_iff₀ hu).mp (Int.lt_floor_add_one (x/unit k))
  rw [abs_le]; constructor <;> linarith

lemma floor (z : ℂ) (k : ℕ) : components (z-down (unit k) z) ≤ 2*unit k := by
  rw [two_mul]; exact add_le_add (coordinate z.re _) (coordinate z.im _)

def factors (t : Tree) := ((points t).map fun z => X-C z).prod

lemma encoded (t : Tree) : ∀ z ∈ points t, Dyadic z := by
  induction t with
  | point z h _ => simpa [points] using h
  | join a b _ ha hb => exact List.forall_mem_append.mpr ⟨ha,hb⟩

lemma monic (t : Tree) : (factors t).Monic := by
  induction t with
  | point z _ _ => simpa [factors,points] using monic_X_sub_C z
  | join a b _ ha hb => simpa [factors,points] using ha.mul hb

theorem product_bound (t : Tree) : Product (points t).length (factors t) (row t) (error t) := by
  induction t with
  | point z h k =>
    simpa only [factors,points,List.map_singleton,List.prod_singleton,List.length_singleton,row,error]
      using Product.one z (down (unit k) z) (unit k) (coordinate z.re k) (coordinate z.im k)
  | join a b k ha hb =>
    simp only [factors,points,List.length_append,List.map_append,List.prod_append] at *
    exact ha.join hb _ (unit k) _ (fun _ _ => floor ..) le_rfl

def low (p : ℂ[X]) (k i : ℕ) := ⌊Endpoint.peak (p.coeff i)/unit k⌋₊

def high (p : ℂ[X]) (t : Tree) (k i : ℕ) :=
  let a := p.coeff (points t).length
  ⌈(components (a*row t i - p.coeff i) + components a * error t)/unit k⌉₊

def check (p : ℂ[X]) (t : Tree) (k : ℕ) :=
  Ratio.scan (low p k) (high p t k) (points t).length

lemma upper (p : ℂ[X]) (t : Tree) (k i : ℕ) (hi : i ≤ (points t).length) :
    ‖(product (p.coeff (points t).length) (points t)-p).coeff i‖ ≤ unit k * high p t k i := by
  refine (compare_one (product_bound t) p i hi).trans ?_
  refine (add_le_add (Complex.norm_le_abs_re_add_abs_im _) le_rfl).trans ?_
  rw [mul_comm (unit k),← div_le_iff₀ (positive k)]
  exact Nat.le_ceil _

lemma leading (t : Tree) (z : ℂ) : (product z (points t)).coeff (points t).length = z := by
  have h : (factors t).natDegree = (points t).length := by
    simpa [factors,product] using (product_spec (one_ne_zero : (1:ℂ) ≠ 0) (points t)).2.1
  have hc := (monic t).coeff_natDegree
  rw [h] at hc
  change (C z*factors t).coeff _ = _
  rw [coeff_C_mul,hc,mul_one]

def accept (p : ℂ[X]) (t : Tree) (k : ℕ) {ε : ℝ}
    (pos : 0 < (check p t k).2) (budget : 2*((check p t k).1:ℝ) ≤ ε*(check p t k).2) :
    Accepted (points t).length p ε where
  points := points t
  length := rfl
  encoded := encoded t
  test := by
    refine .scan (positive k).le (low p k) (high p t k) ?_
      (fun i hi => upper p t k i hi.le) (leading ..) pos budget
    intro i _
    rw [mul_comm]
    have nn : 0 ≤ Endpoint.peak (p.coeff i) := (abs_nonneg _).trans (le_max_left ..)
    exact ((le_div_iff₀ (positive k)).mp (Nat.floor_le
      (div_nonneg nn (positive k).le))).trans (max_le
        (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _))

def attempt (p : ℂ[X]) (t : Tree) (k : ℕ) (ε : ℝ) :
    Option (Accepted (points t).length p ε) :=
  if h : 0 < (check p t k).2 ∧ 2*((check p t k).1:ℝ) ≤ ε*(check p t k).2
  then some (accept p t k h.1 h.2) else none

end CertifiedRoots.AllRoots.ProductTree
