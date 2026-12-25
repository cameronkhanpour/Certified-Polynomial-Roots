import Mathlib.Data.Nat.Size
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Arithmetic and error transport for dyadic recovery

These are exact lemmas for the integer parameters and the certificate.
They do not model floating point, the geometry of root subdivision, or
the control flow of the C and Python programs.
-/

namespace CertifiedRoots.DyadicRecovery

/-- A convenient bound for the bit length in `plan`. -/
theorem four_size {L : ℕ} (h : 21 ≤ L) : 4 * L.size ≤ L := by
  by_cases H : L.size ≤ 5
  · omega
  have aux : ∀ k : ℕ, 6 ≤ k → 4*k ≤ 2^(k-1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [show k+1-1 = (k-1)+1 by omega, pow_succ]
      omega
  have hs : 2^(L.size-1) ≤ L := Nat.lt_size.mp (by omega)
  exact (aux L.size (by omega)).trans hs

/-- The bit budget before the degree-dependent selection loss is added. -/
def base (L g C A : ℕ) : ℕ := 2*(L+11+2*g)+C+A+44

/-- For the derivative loss u = ceil(d/16) the selection cutoff
uses at most u+4 bits to encode d. -/
theorem degree_size (d : ℕ) : d.size ≤ (d+15)/16+4 := by
  apply Nat.size_le.mpr
  have h : (d+15)/16 < 2^((d+15)/16) := Nat.lt_two_pow_self
  rw [pow_add]
  omega

theorem depth_size {x L : ℕ} (hL : 21 ≤ L) (hx : x ≤ 31*L+7) : x.size ≤ L := by
  apply Nat.size_le.mpr
  apply lt_of_le_of_lt hx
  clear hx
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

/-- The working budget in `dyadic_restart.plan`. Use the larger C to
compute d and omit the span term from C on a full chart. The optional
short full chart can instead take d=n when n ≤ 29L. -/
theorem budget {b τ T s n g d : ℕ} (hb : 1 ≤ b) (ht : 3 ≤ τ) (hT : 1 ≤ T)
    (hs : s ≤ b+τ+T+16) :
    let L := b+τ+T+16
    let C₀ := τ+3*T+s+6
    let A := τ+T+2
    let X := base L g C₀ A + τ+T+2*s+16
    let u := (d+15)/16
    let C := if d=n ∧ s=L then τ+3*T+6 else C₀
    let R := b+3+g+u+9+τ+T+6+g
    let J := R+u+9
    let m := J+C+16+A+8
    let G := m+J+20
    let D := R+C+d.size+12
    let p := G+T+18+(d+3)/4+16*(max d (max D (m+2))).size+64
    g ≤ T+32+5*L.size →
    (d = min n ((12*X+10)/11) ∨ (d=n ∧ n≤29*L)) →
    g ≤ 4*L ∧ d ≤ 29*L ∧ D ≤ m+2 ∧ m+2 ≤ 31*L ∧ 17 ≤ m ∧
      G ≤ 31*L ∧ p < 65*L ∧ (d = n ∨ 6*(G+τ+T+2*s+12) ≤ 7*d) := by
  intro L C₀ A X u C R J m G D p hg hd
  have hL : 21 ≤ L := by dsimp [L]; omega
  have hn := four_size hL
  have hlg : g ≤ 4*L := by dsimp [L] at *; omega
  have hc : C₀ + 51 ≤ 4*L := by dsimp [C₀,L]; omega
  have hC : C ≤ C₀ := by dsimp [C,C₀]; split <;> omega
  have ha : A+15 ≤ L := by dsimp [A,L]; omega
  have hτ : τ+T+17 ≤ L := by dsimp [L]; omega
  have hX : X+1 ≤ 26*L := by dsimp [X,base]; omega
  have hd' : d ≤ 29*L := by omega
  have hr : R = L+2+2*g+u := by dsimp [R,L]; omega
  have hj : J = L+11+2*g+2*u := by dsimp [J]; omega
  have hu : 16*u ≤ d+15 := Nat.mul_div_le _ _
  have hdepth : D ≤ m+2 := by
    have h : d.size ≤ u+4 := degree_size d
    dsimp [D,m]
    omega
  have hG : G = base L g C A + 4*u := by dsimp [G,m,base]; omega
  have hG' : G ≤ 31*L := by dsimp [base] at hG; omega
  have hm : m+2 ≤ 31*L := by dsimp [G] at hG'; omega
  have hsize : (max d (max D (m+2))).size ≤ L := depth_size hL (by omega)
  refine ⟨hlg,hd',hdepth,hm,by dsimp [m]; omega,hG',?_,?_⟩
  · dsimp [p]
    omega
  · dsimp [X,base] at hd
    dsimp [base] at hG
    omega

/-- The dyadic rings use at most 48n charts in either orientation,
including artificially small spans. -/
theorem chart_count {n s : ℕ} (hn : 0 < n) :
    8 * (3 * 2 ^ max 1 ((n-1)/s).size - 2) ≤ 48*n := by
  let t := ((n-1)/s).size
  have hu : 2 ^ max 1 t ≤ 2*n := by
    by_cases h : t ≤ 1
    · rw [max_eq_left h]; omega
    have hl : 2^(t-1) ≤ (n-1)/s := Nat.lt_size.mp (by change t-1 < t; omega)
    have hq := Nat.div_le_self (n-1) s
    rw [max_eq_right (by omega : 1 ≤ t), show t = t-1+1 by omega, pow_succ]
    omega
  change 8 * (3 * 2 ^ max 1 t - 2) ≤ _
  omega

/-- Even five exclusions per visited cell leave an available index in
the upper half of the selection grid. -/
theorem grid_capacity {n L T d D charts : ℕ} (hn : 0 < n) (ht : n < 2^T)
    (hL : 21 ≤ L) (hd : d ≤ 29*L) (hD : D ≤ 31*L) (hc : charts ≤ 48*n) :
    5*charts*(1+2^25*d*D) < 2^(T+32+5*L.size-1) := by
  have hsize : 4 < L.size := Nat.lt_size.mpr (by omega)
  have hpow : L^2 ≤ 2^(2*L.size) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_size_self L).le _
  have hs : 43 + 2*L.size ≤ 31 + 5*L.size := by omega
  have hl : 1 ≤ L^2 := by nlinarith
  calc
    5*charts*(1+2^25*d*D)
      ≤ 5*(48*n)*(L^2+2^25*(29*L)*(31*L)) := by gcongr
    _ = n * ((5*48*(1+2^25*29*31))*L^2) := by ring
    _ < n * (2^43 * L^2) := by gcongr; decide
    _ ≤ 2^T * (2^43 * 2^(2*L.size)) := by gcongr
    _ = 2^(T+(43+2*L.size)) := by rw [pow_add, pow_add]
    _ ≤ 2^(T+32+5*L.size-1) := by exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Each contribution to the normalized initial error is at most half
of the bound `2^(-ceil(d/8)-12a-48)`. The inequalities below clear powers
of two and so involve only natural numbers. -/
theorem graeffe_initial {d D T G : ℕ} (hd : 1 ≤ d) (hD : d ≤ D) :
    let a := d.size
    let p := G+T+18+(d+3)/4+16*D.size+64
    let q := (d+7)/8+16*a+64
    let r := (d+7)/8+12*a+49
    d*(D+1)*(2*d+4) * 2^((d+9)/10+3+G+r) ≤ 2^p ∧
    (2*d+3)*2^r ≤ 2^q := by
  intro a p q r
  have h : a ≤ D.size := Nat.size_le_size hD
  have h1 : d < 2^a := Nat.lt_size_self d
  have h2 : D+1 ≤ 2^D.size := Nat.lt_size_self D
  have h3 : 2*d+4 ≤ 2^(a+3) := by rw [pow_add]; omega
  constructor
  · calc
      _ ≤ 2^a*2^D.size*2^(a+3)*2^((d+9)/10+3+G+r) := by gcongr
      _ ≤ 2^p := by
        rw [← pow_add, ← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by dsimp [p,r]; omega)
  · calc
      _ ≤ 2^(a+3)*2^r := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2^q := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by dsimp [q,r]; omega)

/-- The number of root squarings, the loss in the error recurrence
and a uniform margin for the integer comparison. -/
theorem graeffe_growth {d : ℕ} (hd : 1 ≤ d) :
    let a := d.size
    let r := (a+4).size
    a+5 ≤ 2^r ∧ 2^r ≤ 2*(a+4) ∧ 3*r+2*2^r ≤ 7*a+22 ∧
    (r+1)*2^(7*a+22+(d+9)/10+6) < 2^((d+7)/8+12*a+48) := by
  intro a r
  have ha : 0 < a := Nat.size_pos.mpr hd
  have hr : 0 < r := Nat.size_pos.mpr (by omega)
  have lo : a+4 < 2^r := Nat.lt_size_self _
  have hi : 2^r ≤ 2*(a+4) := by
    have H : 2^(r-1) ≤ a+4 := Nat.lt_size.mp (by change r-1 < r; omega)
    rw [show r = r-1+1 by omega, pow_succ]
    omega
  have hr' : r ≤ a+2 := by
    apply Nat.size_le.mpr
    rw [pow_add]
    have : a < 2^a := Nat.lt_two_pow_self
    omega
  refine ⟨by omega,hi,by omega,?_⟩
  calc
    _ ≤ 2^r*2^(7*a+22+(d+9)/10+6) := Nat.mul_le_mul_right _ (show r < 2^r from Nat.lt_two_pow_self)
    _ < _ := by
      rw [← pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by omega)

/-- The loss due to the repeated factors in the root-squaring estimate
is bounded by a *single* power of two per degree. -/
theorem graeffe_product (r : ℕ) :
    ∏ j ∈ Finset.range r, (1 + (1/2 : ℝ)^(2^j)) ≤ 2 := by
  have aux : ∀ k : ℕ, (1 - (1/2 : ℝ)) *
      ∏ j ∈ Finset.range k, (1 + (1/2 : ℝ)^(2^j)) = 1 - (1/2 : ℝ)^(2^k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ih, pow_succ (2 : ℕ) k, pow_mul]
      ring
  linarith [aux r, show 0 ≤ (1/2 : ℝ)^(2^r) by positivity]

/-- The loss from the radius-64 derivative test is at most one bit
per block of 16 factors. -/
theorem derivative_margin (d : ℕ) :
    (1/2 : ℝ)^((d+15)/16) ≤ (63/65 : ℝ)^d := by
  calc
    _ ≤ ((63/65 : ℝ)^16)^((d+15)/16) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ _ := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

/-- The chart substitution by a corner of component norm 1/4 and a
half-width of 1/2 cannot increase a previously enclosed coefficient error. -/
theorem contraction {e : ℕ → ℝ} (d : ℕ) (he : ∀ j, 0 ≤ e j) :
    ∑ j ∈ Finset.range (d+1), e j * (3/4 : ℝ)^j ≤ ∑ j ∈ Finset.range (d+1), e j := by
  exact Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_right (he j) (pow_le_one₀ (by norm_num) (by norm_num))


/-- No independence is needed for the error propagation at a product
node, including a square. This lemma is pointwise in the arc. -/
theorem arc_join {A B a b c : ℂ} {ea eb sa sb t : ℝ}
    (ha : ‖A-a‖ ≤ ea) (hb : ‖B-b‖ ≤ eb)
    (hsa : ‖a‖ ≤ sa) (hsb : ‖b‖ ≤ sb) (ht : ‖a*b-c‖ ≤ t) :
    ‖A*B-c‖ ≤ (sa+ea)*eb + sb*ea + t := by
  have hA : ‖A‖ ≤ sa+ea := by
    calc
      _ = ‖a+(A-a)‖ := by ring_nf
      _ ≤ ‖a‖+‖A-a‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hsa ha
  calc
    _ = ‖(A*(B-b)+b*(A-a))+(a*b-c)‖ := by ring_nf
    _ ≤ (‖A*(B-b)‖+‖b*(A-a)‖)+‖a*b-c‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := by
      rw [norm_mul,norm_mul]
      exact add_le_add (add_le_add
        (mul_le_mul hA hb (norm_nonneg _) ((norm_nonneg _).trans hA))
        (mul_le_mul hsb ha (norm_nonneg _) ((norm_nonneg _).trans hsb))) ht

/-- A finite product bound that avoids any transcendental estimate
when converting the displacement inequalities to the advertised target. -/
theorem finite_product (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 - n*x)*(1+x)^n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_comm ((1+x)^n), ← mul_assoc, Nat.cast_succ]
    exact le_trans (mul_le_mul_of_nonneg_right
      (show (1 - ((n:ℝ)+1)*x)*(1+x) ≤ 1 - n*x by
        nlinarith [show 0 ≤ ((n:ℝ)+1)*x^2 by positivity]) (by positivity)) ih

/-- The exact aggregate bound for either integer exit, once the shared
coefficient change is at most ε/4 and each relative root displacement
is at most ε/(4n²). Both implementations use stricter constants. -/
theorem whole_list (n : ℕ) {ε η ρ : ℝ} (ht : 0 < ε) (hle : ε ≤ 1)
    (he : 0 ≤ η) (hr : 0 ≤ ρ) (he' : η ≤ ε/4)
    (hr' : (n:ℝ)^2*ρ ≤ ε/4) :
    (1+η)*(1+n*ρ)^n - 1 < ε := by
  have hm : (1-ε/4)*(1+(n:ℝ)*ρ)^n ≤ 1 := by
    refine le_trans ?_ (finite_product n (show 0 ≤ (n:ℝ)*ρ by positivity))
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hpos : 0 < 1-ε/4 := by linarith
  have hp : (1-ε/4)*((1+η)*(1+n*ρ)^n) ≤ 1+η := by
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) hm
  have hq : 1+η < (1-ε/4)*(1+ε) := by nlinarith
  exact sub_lt_iff_lt_add.mpr (by
    rw [add_comm ε]
    exact (mul_lt_mul_iff_right₀ hpos).mp (lt_of_le_of_lt hp hq))

end CertifiedRoots.DyadicRecovery
