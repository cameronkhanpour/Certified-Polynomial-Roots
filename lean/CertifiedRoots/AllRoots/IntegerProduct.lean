import CertifiedRoots.AllRoots.Butterfly
import CertifiedRoots.AllRoots.GridTree

/-! Signed radix-two multiplication of two finite Gaussian integer
rows. Both transform parameters are computed from the operands. -/
noncomputable section
namespace CertifiedRoots.AllRoots.IntegerProduct
open Polynomial Finset Convolution

def embed (z : ℤ × ℤ) : ℂ := ⟨z.1,z.2⟩
def Exact (z : ℂ) := ∃ t, z = embed t
def Whole (w : ℂ[X]) := ∀ i, Exact (w.coeff i)

variable {z w : ℂ} {D i b : ℕ}

lemma Exact.zero : Exact 0 := ⟨(0,0),by apply Complex.ext <;> simp [embed]⟩
lemma Exact.nat (n : ℕ) : Exact (n:ℂ) :=
  ⟨(n,0),by apply Complex.ext <;> simp [embed]⟩

lemma Exact.mul (hz : Exact z) (hw : Exact w) : Exact (z*w) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := hz
  obtain ⟨⟨c,d⟩,rfl⟩ := hw
  exact ⟨(a*c-b*d,a*d+b*c),by apply Complex.ext <;> simp [embed]⟩

lemma Exact.add (hz : Exact z) (hw : Exact w) : Exact (z+w) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := hz
  obtain ⟨⟨c,d⟩,rfl⟩ := hw
  exact ⟨(a+c,b+d),by apply Complex.ext <;> simp [embed]⟩

lemma Exact.pow (hz : Exact z) (n : ℕ) : Exact (z^n) := by
  induction n with
  | zero => rw [pow_zero]; simpa using Exact.nat 1
  | succ n ih => rw [pow_succ]; exact ih.mul hz

def pack (D : ℕ) (x : ℕ → ℤ) := ∑ i ∈ range (D+1), monomial i (x i)

lemma pack_coeff (x : ℕ → ℤ) (D i : ℕ) :
    (pack D x).coeff i = if i ≤ D then x i else 0 := by
  rw [pack,finsetSum_coeff]
  by_cases h : i ≤ D
  · rw [ite_eq_left h,sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le h))]
    · simp
    intro j _ hj; simp [coeff_monomial,hj]
  · rw [ite_eq_right h]
    exact sum_eq_zero fun j hj => by
      simp [coeff_monomial,show j ≠ i by have := mem_range.mp hj; omega]

def width (D : ℕ) (x : ℕ → ℤ) := (range (D+1)).sup fun i => (x i).natAbs.size

lemma packed_size (x : ℕ → ℤ) (h : width D x ≤ b) : Sized (D+1) b (pack D x) := by
  constructor
  · apply Nat.lt_succ_of_le
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [pack_coeff,ite_eq_right (not_le.mpr hi)]
  · intro i
    rw [pack_coeff]
    split
    case isTrue hi =>
      have t := (le_sup (f:=fun j => (x j).natAbs.size)
        (mem_range.mpr (Nat.lt_succ_of_le hi))).trans h
      have h' : (x i).natAbs ≤ 2^b := (Nat.size_le.mp t).le
      rw [←Int.natCast_natAbs]
      exact_mod_cast h'
    · rw [abs_zero]; positivity

def realPart (x : ℕ → ℂ) (i : ℕ) := ⌊(x i).re⌋
def imagPart (x : ℕ → ℂ) (i : ℕ) := ⌊(x i).im⌋
def bits (D : ℕ) (x : ℕ → ℂ) := max (width D (realPart x)) (width D (imagPart x))

def combine (p q : ℤ[X]) :=
  p.map (Int.castRingHom ℂ) + C Complex.I * q.map (Int.castRingHom ℂ)

lemma combine_coeff (p q : ℤ[X]) (i : ℕ) :
    (combine p q).coeff i = embed (p.coeff i,q.coeff i) := by
  apply Complex.ext <;> simp [combine,embed,coeff_C_mul,coeff_map]

lemma combine_mul (p q r s : ℤ[X]) :
    combine p q * combine r s = combine (p*r-q*s) (p*s+q*r) := by
  simp only [combine,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul]
  have h : (C Complex.I)^2 = (-1:ℂ[X]) := by rw [←map_pow,Complex.I_sq,map_neg,map_one]
  linear_combination (q.map (Int.castRingHom ℂ)*s.map (Int.castRingHom ℂ))*h

lemma pack_eq {x : ℕ → ℂ} (h : ∀ i ≤ D, Exact (x i)) :
    DyadicRecovery.model x D = combine (pack D (realPart x)) (pack D (imagPart x)) := by
  ext i
  rw [combine_coeff,Grid.coeff_model,pack_coeff,pack_coeff]
  split
  case isTrue hi =>
    obtain ⟨⟨a,b⟩,e⟩ := h i hi
    simp [realPart,imagPart,e,embed]
  · apply Complex.ext <;> simp [embed]

def needed (D : ℕ) (x y : ℕ → ℂ) := bits D x + bits D y + (D+1).size + 4

/-- Round the required bit width up to a multiple of the transform length. -/
def block (D : ℕ) (x y : ℕ → ℂ) :=
  2*((needed D x y + 2^(D.size+1) - 1) / 2^(D.size+1))

lemma exponent (D : ℕ) (x y : ℕ → ℂ) :
    block D x y * 2^D.size =
      ((needed D x y + 2^(D.size+1) - 1) / 2^(D.size+1))*2^(D.size+1) := by
  rw [block,pow_succ]
  ring

lemma exponent_min (D : ℕ) (x y : ℕ → ℂ) :
    needed D x y ≤ block D x y*2^D.size ∧
    ∀ t, needed D x y ≤ t*2^(D.size+1) → block D x y*2^D.size ≤ t*2^(D.size+1) := by
  rw [exponent]
  refine ⟨DyadicRecovery.Ring.up (by positivity),?_⟩
  intro t ht
  apply Nat.mul_le_mul_right
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
  rw [Nat.succ_mul]
  have : 0 < 2^(D.size+1) := by positivity
  omega

def product (D : ℕ) (x y : ℕ → ℂ) (i : ℕ) : ℤ × ℤ :=
  let k := block D x y
  let f := fun u => forward D.size k (pack D u)
  (back D.size k (fun j => f (realPart x) j * f (realPart y) j -
    f (imagPart x) j * f (imagPart y) j) i,
   back D.size k (fun j => f (realPart x) j * f (imagPart y) j +
    f (imagPart x) j * f (realPart y) j) i)

theorem correct {x y : ℕ → ℂ} (hx : ∀ i ≤ D, Exact (x i)) (hy : ∀ i ≤ D, Exact (y i))
    (hi : i ≤ 2*D) :
    embed (product D x y i) = (DyadicRecovery.model x D*DyadicRecovery.model y D).coeff i := by
  have len : D+1+(D+1) ≤ 2^(D.size+1)+1 := by
    rw [pow_succ]; have := Nat.lt_size_self D; omega
  have bitsOK : bits D x+bits D y+(D+1).size+3 ≤ block D x y*2^D.size :=
    (Nat.le_succ _).trans (exponent_min D x y).1
  have h := butterflies (packed_size (realPart x) (le_max_left _ (width D (imagPart x))))
    (packed_size (imagPart x) (le_max_right ..))
    (packed_size (realPart y) (le_max_left _ (width D (imagPart y))))
    (packed_size (imagPart y) (le_max_right ..)) le_rfl le_rfl len bitsOK (by omega : i < 2^(D.size+1))
  rw [pack_eq hx,pack_eq hy,combine_mul,combine_coeff]
  exact congrArg embed (Prod.ext h.1 h.2)

end CertifiedRoots.AllRoots.IntegerProduct
