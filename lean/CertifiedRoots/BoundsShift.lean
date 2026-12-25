import CertifiedRoots.BoundsSchur
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

/-!
# An energy bound for one row of the root-to-coefficient derivative
-/

noncomputable section
namespace CertifiedRoots.Bounds.Shift
open Finset
open Polynomial Matrix
open scoped Matrix
variable {n : ℕ}

/-- The coefficients of a polynomial of degree at most n, including
the leading coefficient. -/
def energy (n : ℕ) (p : ℂ[X]) : ℝ := ∑ i ∈ range (n+1), ‖p.coeff i‖^2

def support (n k j : ℕ) : Finset ℕ :=
  if j < k then Ico (k+1) (n+1) else range (k+1)

def sgn (k j : ℕ) : ℂ := if j < k then 1 else -1

/-- Each row contains one translated piece of the coefficient row. -/
def A (n k : ℕ) (p : ℂ[X]) : Schur.Mat n := Matrix.of fun j t =>
    ∑ i ∈ support n k j.val, if i+j.val-k = t.val then sgn k j.val * p.coeff i else 0

lemma slots {k j : Fin n} {i : ℕ} (hi : i ∈ support n k j) :
    i ≤ n ∧ k.val ≤ i+j.val ∧ i+j.val-k.val < n := by
  rw [support] at hi
  split_ifs at hi
  · rw [mem_Ico] at hi
    omega
  rw [mem_range] at hi
  omega

lemma sum_row (p : ℂ[X]) (k j : Fin n) (f : ℕ → ℂ) :
    ∑ t, A n k p j t * f t.val =
      ∑ i ∈ support n k j, sgn k j * p.coeff i * f (i+j.val-k.val) := by
  simp only [A,of_apply,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have hb := (slots hi).2.2
  rw [sum_eq_single (⟨i+j.val-k.val,hb⟩ : Fin n)]
  · simp
  · intro t _ ht
    simp only [ite_eq_right (show i+j.val-k.val ≠ t.val from fun h => ht (Fin.ext h.symm)),
      zero_mul]
  simp

lemma sq_expand (p : ℂ[X]) (k j t : Fin n) :
    ‖A n k p j t‖^2 =
    ∑ i ∈ support n k j, if i+j.val-k.val = t.val then ‖p.coeff i‖^2 else 0 := by
  simp only [A,of_apply]
  by_cases h : ∃ i ∈ support n k j, i+j.val-k.val = t.val
  · obtain ⟨i,hi,he⟩ := h
    have hh (b : ℕ) (hb : b ∈ support n k j) (hne : b ≠ i) :
        b+j.val-k.val ≠ t.val := by
      have := slots hi
      have := slots hb
      omega
    rw [sum_eq_single i (fun b hb hne => ite_eq_right (hh b hb hne)) (by simp [hi]),
      sum_eq_single i (fun b hb hne => ite_eq_right (hh b hb hne)) (by simp [hi])]
    unfold sgn
    split_ifs <;> simp_all
  push Not at h
  rw [sum_eq_zero (fun i hi => ite_eq_right (h i hi)),
    sum_eq_zero (fun i hi => ite_eq_right (h i hi))]
  simp


lemma row_bound (p : ℂ[X]) (k j : Fin n) : ∑ t, ‖A n k p j t‖^2 ≤ energy n p := by
  simp only [sq_expand]
  rw [sum_comm]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun i => ‖p.coeff i‖^2)
    (s:=support n k j) (t:=range (n+1)) (fun i hi => mem_range.mpr (by
      have := slots hi
      omega)) (by intros;positivity))
  apply sum_le_sum
  intro i hi
  have hb := (slots hi).2.2
  rw [sum_eq_single (⟨i+j.val-k.val,hb⟩ : Fin n)]
  · simp
  · intro t _ ht
    exact ite_eq_right (fun h => ht (Fin.ext h.symm))
  simp

lemma matrix_bound (p : ℂ[X]) (k : Fin n) :
    Schur.mass (A n k p) ≤ n * energy n p := by
  refine (sum_le_sum (s:=univ) fun j _ => row_bound p k j).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]



def head (p : ℂ[X]) (k : ℕ) (z : ℂ) := ∑ i ∈ range (k+1), p.coeff i * z^i
def tail (p : ℂ[X]) (n k : ℕ) (z : ℂ) := ∑ i ∈ Ico (k+1) (n+1), p.coeff i * z^(i-k)

lemma head_eq (q : ℂ[X]) (z : ℂ) (k : ℕ) :
    head (q*(X-C z)) k z = -(q.coeff k * z^(k+1)) := by
  induction k with
  | zero => simp [head,mul_sub,coeff_mul_C]
  | succ k ih =>
    unfold head at ih ⊢
    rw [sum_range_succ,ih,coeff_mul_X_sub_C,pow_succ z (k+1)]
    ring

lemma tail_eq (q : ℂ[X]) (z : ℂ) {k n : ℕ} (hk : k ≤ n) :
    tail (q*(X-C z)) n k z = q.coeff k * z - q.coeff n * z^(n+1-k) := by
  induction n, hk using Nat.le_induction with
  | base => simp [tail]
  | succ n hk ih =>
    unfold tail at ih ⊢
    rw [sum_Ico_succ_top (by omega),ih,coeff_mul_X_sub_C,
        show n+1+1-k=n+1-k+1 by omega,pow_succ z (n+1-k)]
    ring

lemma eigen (p q : ℂ[X]) (k j : Fin n) (z : ℂ) (hp : p = q*(X-C z)) (hq : q.natDegree < n) :
    ∑ t, A n k p j t * z^t.val = z^j.val * (z * q.coeff k) := by
  rw [sum_row p k j (fun i => z^i)]
  by_cases h : j.val < k.val
  · have he : (∑ i ∈ support n k j, sgn k j * p.coeff i * z^(i+j.val-k.val)) =
       z^j.val * tail p n k z := by
      simp only [support,sgn,h,↓reduceIte,one_mul,tail,Finset.mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [mem_Ico] at hi
      rw [show i+j.val-k.val = j.val+(i-k.val) by omega,pow_add]
      ring
    rw [he,hp,tail_eq _ _ k.isLt.le,coeff_eq_zero_of_natDegree_lt hq]
    ring
  have he : (∑ i ∈ support n k j, sgn k j * p.coeff i * z^(i+j.val-k.val)) =
      -(z^(j.val-k.val) * head p k z) := by
    simp only [support,sgn,h,↓reduceIte,head,Finset.mul_sum,← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [show i+j.val-k.val = j.val-k.val+i by omega,pow_add]
    ring
  rw [he,hp,head_eq,pow_succ]
  have h' : z^(j.val-k.val) * z^k.val = z^j.val := by rw [←pow_add,Nat.sub_add_cancel (le_of_not_gt h)]
  linear_combination q.coeff k * z * h'



theorem schur {p : ℂ[X]} {q : Fin n → ℂ[X]} {z : Fin n → ℂ} (hz : Function.Injective z)
    (hp : ∀ i, p = q i * (X-C (z i))) (hq : ∀ i, (q i).natDegree < n) (k : Fin n) :
    ∑ i, ‖z i * (q i).coeff k‖^2 ≤ n * energy n p := by
  refine le_trans (Schur.bound (A := A n k p) (B:=(vandermonde z)ᵀ) ?_ ?_) (matrix_bound p k)
  · rw [det_transpose]
    exact det_vandermonde_ne_zero_iff.mpr hz
  ext j i
  rw [Matrix.mul_apply,Matrix.mul_diagonal]
  simp only [transpose_apply,vandermonde_apply]
  exact eigen p (q i) k j (z i) (hp i) (hq i)

variable {Z : Type*} [DecidableEq Z]

def row (c : ℂ) (r : Z → ℂ) (s : Finset Z) :=
  C c * ∏ i ∈ s, (X-C (r i))

lemma remove (c : ℂ) (r : Z → ℂ) {s : Finset Z} {i : Z} (hi : i ∈ s) :
    row c r s = row c r (s.erase i) * (X-C (r i)) := by
  rw [row,row,mul_assoc,prod_erase_mul _ _ hi]

omit [DecidableEq Z] in
lemma degree_bound (c : ℂ) (r : Z → ℂ) (s : Finset Z) :
    (row c r s).natDegree ≤ s.card := by
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_C,zero_add]
  refine (natDegree_prod_le s _).trans ?_
  simp

theorem distinct (c : ℂ) (r : Z → ℂ) (s : Finset Z) (hr : Function.Injective r) (k : ℕ) :
    ∑ i ∈ s, ‖r i * (row c r (s.erase i)).coeff k‖^2 ≤
     s.card * energy s.card (row c r s) := by
  by_cases hk : k < s.card
  · let e := (equivFin s).symm
    have he := schur (p:=row c r s) (q:=fun i => row c r (s.erase (e i).val))
      (z:=fun i => r (e i).val) (hr.comp (Subtype.val_injective.comp e.injective))
      (fun i => remove _ _ (e i).property)
      (fun i => (degree_bound _ _ _).trans_lt (card_erase_lt_of_mem (e i).property))
      ⟨k,hk⟩
    rw [← sum_attach]
    change (∑ x : s, ‖r x.val * (row c r (s.erase x.val)).coeff k‖^2) ≤ _
    rw [← Equiv.sum_comp e]
    exact he
  rw [sum_eq_zero (fun i hi => by
    rw [coeff_eq_zero_of_natDegree_lt ((degree_bound _ _ _).trans_lt
        ((card_erase_lt_of_mem hi).trans_le (le_of_not_gt hk)))]
    simp)]
  unfold energy
  positivity

theorem continuous_coeff (c : ℂ) (s : Finset Z) (k : ℕ) :
    Continuous (fun r : Z → ℂ => (row c r s).coeff k) := by
  induction s using Finset.induction_on generalizing k with
  | empty => simp [row,continuous_const]
  | @insert i s hi ih =>
    have h (r : Z → ℂ) : row c r (insert i s) = row c r s * (X-C (r i)) := by
      rw [remove _ _ (mem_insert_self _ _),erase_insert hi]
    cases k
    · simp [h,mul_sub]
      exact (ih 0).mul (continuous_apply i)
    simp only [h,coeff_mul_X_sub_C]
    exact (ih _).sub ((ih _).mul (continuous_apply _))

open Filter Topology

variable [Fintype Z]

omit [DecidableEq Z] in
theorem near_injective (r : Z → ℂ) :
    ∃ v : ℝ → Z → ℂ, Tendsto v (𝓝[>] (0:ℝ)) (𝓝 r) ∧
     ∀ᶠ t in 𝓝[>] (0:ℝ), Function.Injective (v t) := by
  let f (i : Z) : ℂ := ((Fintype.equivFin Z i).val:ℂ)
  have hf : Function.Injective f := by
    intro i j h
    apply (Fintype.equivFin Z).injective
    apply Fin.ext
    unfold f at h
    exact_mod_cast h
  let v (t : ℝ) (i : Z) : ℂ := r i + t*f i
  have h0 : v 0 = r := by ext i; simp [v]
  have ht : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 r) := by
    have hh : Continuous v := by unfold v; fun_prop
    simpa only [ContinuousWithinAt,h0] using hh.continuousWithinAt (x:=0) (s:=Set.Ioi 0)
  refine ⟨v,ht,?_⟩
  suffices ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j, v t i = v t j → i = j by
    exact this.mono fun t h i j he => h i j he
  rw [eventually_all]
  intro i
  rw [eventually_all]
  intro j
  by_cases h : r i = r j
  · filter_upwards [self_mem_nhdsWithin] with t ht'
    have hp : (t:ℂ) ≠ 0 := by exact_mod_cast (show 0 < t from ht').ne'
    simp only [v,h,add_right_inj]
    exact fun he => hf (mul_left_cancel₀ hp he)
  have hs := (tendsto_pi_nhds.mp ht i).sub (tendsto_pi_nhds.mp ht j)
  filter_upwards [hs.eventually_ne (sub_ne_zero.mpr h)] with _ ht'
  exact fun he => (ht' (sub_eq_zero.mpr he)).elim



/-- Uniform square sum for arbitrary factors, including collisions and
zeros. No division by the discriminant occurs in the estimate. -/
theorem sensitivities (c : ℂ) (r : Z → ℂ) (s : Finset Z) (k : ℕ) :
    ∑ i ∈ s, ‖r i * (row c r (s.erase i)).coeff k‖^2 ≤
     s.card * energy s.card (row c r s) := by
  obtain ⟨v,hv,he⟩ := near_injective r
  have h1 : Continuous (fun u : Z → ℂ => ∑ i ∈ s, ‖u i * (row c u (s.erase i)).coeff k‖^2) :=
    continuous_finsetSum _ (fun i _ =>
      ((continuous_apply i).mul (continuous_coeff c (s.erase i) k)).norm.pow _)
  have h2 : Continuous (fun u : Z → ℂ => (s.card:ℝ) * energy s.card (row c u s)) :=
    continuous_const.mul (continuous_finsetSum (range (s.card+1)) (fun i _ => (continuous_coeff c s i).norm.pow 2))
  exact le_of_tendsto_of_tendsto (h1.continuousAt.tendsto.comp hv)
    (h2.continuousAt.tendsto.comp hv) (he.mono fun t h => distinct c _ s h k)

end CertifiedRoots.Bounds.Shift
