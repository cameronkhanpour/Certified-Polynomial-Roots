import CertifiedRoots.AllRoots.Multiplication
import CertifiedRoots.AllRoots.FactorCalculus
import CertifiedRoots.AllRoots.Largest

/-! The sparse quotient inequality. Evaluation uses a Vandermonde
matrix only for distinct roots. A punctured-neighborhood limit at a
fixed threshold gives the result for multisets, including multiple zeros. -/
noncomputable section
namespace CertifiedRoots.AllRoots
open Polynomial FastStage2 Finset DyadicRecovery.Rows Filter
open scoped Topology
variable {n : ℕ} {R : ℝ}

/-- Delete precisely one occurrence in the product. -/
def column (c : ℂ) (r : Fin n → ℂ) (i : Fin n) : ℂ[X] :=
  C (-r i) * lagrangeQ c r i

namespace Sparse
private def row (R : ℝ) (p : ℂ[X]) (j : ℕ) := p.coeff j * (R:ℂ)^j
private def quot (R : ℝ) (p : ℂ[X]) (j : ℕ) := p.coeff j * (R:ℂ)^(j+1)

private theorem scaled (hr : 0 < R) (c : ℂ) (r : Fin n → ℂ) (i : Fin n) :
    Division n (row R (prodPoly c r)) (quot R (lagrangeQ c r i)) (r i / R) := by
  have nz : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [prodPoly_eq_mul_lagrangeQ c r i]
  constructor
  · simp [row,quot,sub_mul]
    field_simp
  · intro j
    simp only [row,quot,sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,pow_succ]
    field_simp
  · simp [quot,coeff_eq_zero_of_natDegree_lt (lagrange_degree_lt (n:=n) (Nat.zero_lt_of_lt i.isLt) c r i)]

private def lhs (R : ℝ) (s : Finset ℕ) (w : ℕ → ℂ) (c : ℂ) (r : Fin n → ℂ) :=
  ∑ i, ‖∑ j ∈ s, (column c r i).coeff j * (w j * (R:ℂ)^j)‖^2

private theorem distinct (hr : 0 < R) (c : ℂ) (r : Fin n → ℂ) (inj : Function.Injective r)
    (s : Finset ℕ) (hs : s ⊆ range (n+1)) (w : ℕ → ℂ) (hw : ∀ j, ‖w j‖ ≤ 1)
    {B : ℝ} (hb : 0 ≤ B) :
    lhs R s w c r ≤ (n:ℝ)*(n+1)/2 * (cap n s.card R (prodPoly c r) B)^2 := by
  let a := row R (prodPoly c r)
  let M := operator n s w a
  have nz : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let x := fun i => r i / (R:ℂ)
  have xi : Function.Injective x := fun _ _ h => inj ((div_left_inj₀ nz).mp h)
  let e := fun i => ∑ j ∈ s, x i * quot R (lagrangeQ c r i) j * w j
  have eq (i) : (∑ j ∈ s, (column c r i).coeff j * (w j * (R:ℂ)^j)) = -e i := by
    unfold e
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [column,coeff_C_mul,x,quot,pow_succ]
    field_simp
  unfold lhs
  simp_rw [eq,norm_neg]
  refine (frobenius M x e xi (fun i => evaluate (scaled hr c r i) s hs w)).trans ?_
  have h := operator_bound s hs w a hw hb
  have eq' (j) : ‖a j‖ = wt R (prodPoly c r) j := by
    simp [a,row,wt,Complex.norm_real,abs_of_pos hr]
  simp_rw [eq'] at h
  refine (pow_le_pow_left₀ (norm_nonneg M) h 2).trans_eq ?_
  rw [mul_pow,scale_sq]
  rfl

private theorem separate (r : Fin n → ℂ) :
    ∀ᶠ t : ℂ in 𝓝[≠] 0, Function.Injective (fun i => r i + t*i.val) := by
  suffices ∀ᶠ t : ℂ in 𝓝[≠] 0, ∀ i j, r i + t*i.val = r j + t*j.val → i = j from
    this.mono fun _ h _ _ => h _ _
  simp only [eventually_all]
  intro i j
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ _ => hij
  have hne : (i.val:ℂ) ≠ j.val := by exact_mod_cast (mt Fin.ext hij)
  let a := (r j - r i) / ((i.val:ℂ)-j.val)
  have avoid : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ a := by
    by_cases h : 0 = a
    · rw [← h]; exact self_mem_nhdsWithin
    exact eventually_ne_nhdsWithin h
  filter_upwards [avoid] with t ht eq
  apply (ht _).elim
  unfold a
  rw [eq_div_iff (sub_ne_zero.mpr hne)]
  linear_combination eq

theorem threshold (hr : 0 < R) (c : ℂ) (r : Fin n → ℂ)
    (s : Finset ℕ) (hs : s ⊆ range (n+1)) (w : ℕ → ℂ) (hw : ∀ j, ‖w j‖ ≤ 1)
    {B : ℝ} (hb : 0 ≤ B) :
    ∑ i, ‖∑ j ∈ s, (column c r i).coeff j * (w j * (R:ℂ)^j)‖^2 ≤
      (n:ℝ)*(n+1)/2 * (cap n s.card R (prodPoly c r) B)^2 := by
  let z := fun (t : ℂ) (i : Fin n) => r i + t*i.val
  have hz (i) : Continuous (fun t => z t i) := by unfold z; fun_prop
  have left : Continuous (fun t => lhs R s w c (z t)) := by
    unfold lhs
    refine continuous_finsetSum _ fun i _ => Continuous.pow (Continuous.norm ?_) _
    refine continuous_finsetSum _ fun j _ => Continuous.mul ?_ continuous_const
    simp only [column,coeff_C_mul]
    exact (hz i).neg.mul (continuous_factors c _ z hz j)
  have right : Continuous (fun t => (n:ℝ)*(n+1)/2 *
      (cap n s.card R (prodPoly c (z t)) B)^2) := by
    have good : Continuous (fun t => ∑ j ∈ range (n+1),
        max (wt R (prodPoly c (z t)) j - B) 0) := by
      apply continuous_finsetSum
      intro j _
      have h : Continuous (fun t => wt R (prodPoly c (z t)) j) :=
        (continuous_factors c univ z hz j).norm.mul continuous_const
      exact (h.sub continuous_const).max continuous_const
    have capCont : Continuous (fun t => cap n s.card R (prodPoly c (z t)) B) :=
      continuous_const.add good
    exact continuous_const.mul (capCont.pow 2)
  have h := le_of_tendsto_of_tendsto (left.continuousWithinAt (s:={0}ᶜ) (x:=0)).tendsto
    (right.continuousWithinAt (s:={0}ᶜ) (x:=0)).tendsto
    ((separate r).mono fun t ht => distinct hr c (z t) ht s hs w hw hb)
  simpa only [lhs,show z 0 = r by ext; simp [z]] using h

end Sparse

/-- Lemma 3.3 at any positive variable scale, with the maximizing
coefficient subset constructed inside the proof. -/
theorem sparse_test (hr : 0 < R) (c : ℂ) (r : Fin n → ℂ)
    (s : Finset ℕ) (hs : s ⊆ range (n+1)) (w : ℕ → ℂ) (hw : ∀ j, ‖w j‖ ≤ 1) :
    ∃ b ⊆ range (n+1), b.card = s.card ∧
      ∑ i, ‖∑ j ∈ s, (column c r i).coeff j * (w j * (R:ℂ)^j)‖^2 ≤
        (n:ℝ)*(n+1)/2 * (∑ j ∈ b, wt R (prodPoly c r) j)^2 := by
  have ne : ((range (n+1)).powersetCard s.card).Nonempty :=
    ⟨s,mem_powersetCard.mpr ⟨hs,rfl⟩⟩
  obtain ⟨b,hb,hm⟩ := exists_max_image _ (fun b => ∑ j ∈ b, wt R (prodPoly c r) j) ne
  obtain ⟨sub,len⟩ := mem_powersetCard.mp hb
  refine ⟨b,sub,len,?_⟩
  rcases b.eq_empty_or_nonempty with rfl|hn
  · have := card_eq_zero.mp len.symm
    simp [this]
  obtain ⟨j,_,high,low⟩ := cutoff sub hn (wt R (prodPoly c r))
    (fun b hb eq => hm b (mem_powersetCard.mpr ⟨hb,eq.trans len⟩))
  rw [← cap_exact sub high low,len]
  exact Sparse.threshold hr c r s hs w hw (pos hr _ j)

end CertifiedRoots.AllRoots
