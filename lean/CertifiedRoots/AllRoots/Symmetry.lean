import CertifiedRoots.AllRoots.Estimates
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Dominance for every symmetric norm. Pair the largest coefficient
magnitudes with the largest weights of a norming functional, then
peel one constant layer at a time. This proof also allows seminorms. -/
noncomputable section
namespace CertifiedRoots.AllRoots
open Finset Polynomial DyadicRecovery.Rows
variable {m n : ℕ}

private theorem pair_weights (x w : Fin m → ℝ) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i j, w i < w j → x (σ i) ≤ x (σ j) := by
  let p := Tuple.sort w
  let q := Tuple.sort x
  refine ⟨p.symm.trans q,fun i j h => Tuple.monotone_sort x ?_⟩
  change p.symm i ≤ p.symm j
  by_contra! lt
  have hm : w (p (p.symm j)) ≤ w (p (p.symm i)) := Tuple.monotone_sort w lt.le
  rw [p.apply_symm_apply,p.apply_symm_apply] at hm
  exact h.not_ge hm

private theorem weighted (x y : Fin m → ℝ) (hx : ∀ i, 0 ≤ x i)
    (threshold : ∀ t : ℝ, 0 ≤ t →
      ∑ i, max (y i-t) 0 ≤ ∑ i, max (x i-t) 0)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (order : ∀ i j, w i < w j → x i ≤ x j) :
    ∑ i, w i * y i ≤ ∑ i, w i * x i := by
  suffices ∀ s : Finset (Fin m), (∀ i, i ∈ s ↔ 0 < w i) →
      ∑ i ∈ s, w i * y i ≤ ∑ i ∈ s, w i * x i by
    let s := univ.filter fun i => 0 < w i
    have mem (i) : i ∈ s ↔ 0 < w i := by simp [s]
    have eq (f : Fin m → ℝ) : ∑ i ∈ s, w i*f i = ∑ i, w i*f i := by
      refine sum_subset (subset_univ _) ?_
      intro i _ hi
      rw [le_antisymm (le_of_not_gt (mt (mem i).mpr hi)) (hw i),zero_mul]
    simpa only [eq] using this s mem
  intro s
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    intro mem
    rcases s.eq_empty_or_nonempty with rfl|ne
    · simp
    obtain ⟨a,ha,bot⟩ := exists_min_image s x ne
    have mass : ∑ i ∈ s, y i ≤ ∑ i ∈ s, x i := by
      have top : ∑ i, max (x i - x a) 0 = ∑ i ∈ s, (x i-x a) := by
        rw [← sum_subset (subset_univ s)]
        · exact sum_congr rfl (fun i hi => max_eq_left (sub_nonneg.mpr (bot i hi)))
        · intro i _ hi
          have lt := lt_of_le_of_lt (le_of_not_gt (mt (mem i).mpr hi)) ((mem a).mp ha)
          exact max_eq_right (sub_nonpos.mpr (order i a lt))
      have sub : ∑ i ∈ s, (y i - x a) ≤ ∑ i ∈ s, (x i - x a) := by
        rw [← top]
        refine le_trans ?_ (threshold _ (hx _))
        refine (sum_le_sum (fun i _ => le_max_left (y i-x a) (0:ℝ))).trans ?_
        exact sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => le_max_right _ _)
      rw [sum_sub_distrib,sum_sub_distrib] at sub
      linarith
    obtain ⟨b,hb,low⟩ := exists_min_image s w ne
    have pos := (mem b).mp hb
    let u := fun i => max (w i - w b) 0
    let t := s.filter fun i => w b < w i
    have strict : t ⊂ s := (ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨b,hb,by simp⟩
    have hm (i) : i ∈ t ↔ 0 < u i := by
      simp only [t,mem_filter,u,lt_max_iff,lt_self_iff_false,or_false,sub_pos]
      exact and_iff_right_of_imp (fun h => (mem i).mpr (pos.trans h))
    have mono (i j) (lt : u i < u j) : x i ≤ x j := by
      apply order
      exact lt_of_not_ge fun h => lt.not_ge (max_le_max (sub_le_sub h le_rfl) le_rfl)
    have bound := ih t strict u (fun i => le_max_right _ _) mono hm
    have decomp (f : Fin m → ℝ) :
        ∑ i ∈ s, w i*f i = (∑ i ∈ t, u i*f i) + w b * ∑ i ∈ s, f i := by
      rw [sum_subset strict.1 (f:=fun i => u i*f i),mul_sum,← sum_add_distrib]
      · refine sum_congr rfl fun i hi => ?_
        rw [show u i = w i-w b from max_eq_left (sub_nonneg.mpr (low i hi))]
        ring
      · intro i _ hi
        rw [le_antisymm (le_of_not_gt (mt (hm i).mpr hi)) (show 0 ≤ u i from le_max_right ..),
          zero_mul]
    rw [decomp,decomp]
    exact add_le_add bound (mul_le_mul_of_nonneg_left mass pos.le)

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Real coordinate presentation of a symmetric gauge. Invariance
under permutations and sign changes is stated as one condition. -/
def Symmetric (F : (Fin m → ℝ) →ₗ[ℝ] E) :=
  ∀ (x y : Fin m → ℝ) (σ : Equiv.Perm (Fin m)), (∀ i, |y i| = |x (σ i)|) →
    ‖F y‖ = ‖F x‖

theorem symmetric_dominance (F : (Fin m → ℝ) →ₗ[ℝ] E) (sym : Symmetric F)
    (x y : Fin m → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (threshold : ∀ t : ℝ, 0 ≤ t → ∑ i, max (y i-t) 0 ≤ ∑ i, max (x i-t) 0) :
    ‖F y‖ ≤ ‖F x‖ := by
  obtain ⟨φ,hφ,eq⟩ := exists_dual_vector'' ℝ (F y)
  let c := fun i => φ (F (Pi.single i 1))
  have expand (v : Fin m → ℝ) : φ (F v) = ∑ i, c i * v i := by
    have h : ∑ i, v i • (Pi.single i (1:ℝ) : Fin m → ℝ) = v := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [← h]
    simp [map_sum,map_smul,c,mul_comm]
  let w := fun i => |c i|
  obtain ⟨σ,ord⟩ := pair_weights x w
  let z := fun i => if 0 ≤ c i then x (σ i) else -x (σ i)
  have hnorm : ‖F z‖ = ‖F x‖ := sym x z σ fun i => by unfold z; split <;> simp
  have perm (t : ℝ) (ht : 0 ≤ t) : ∑ i, max (y i-t) 0 ≤ ∑ i, max (x (σ i)-t) 0 :=
    (threshold t ht).trans_eq (Equiv.sum_comp σ (fun i => max (x i-t) 0)).symm
  calc
    ‖F y‖ = φ (F y) := eq.symm
    _ ≤ ∑ i, w i * y i := by
      rw [expand]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_abs_self _) (hy i)
    _ ≤ ∑ i, w i * x (σ i) :=
      weighted (x ∘ σ) y (fun i => hx _) perm w (fun _ => abs_nonneg _) ord
    _ = φ (F z) := by
      rw [expand]
      refine sum_congr rfl fun i _ => ?_
      unfold z w
      split
      · rename_i h; rw [abs_of_nonneg h]
      · rename_i h; rw [abs_of_neg (lt_of_not_ge h),neg_mul,mul_neg]
    _ ≤ ‖F z‖ := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      exact (φ.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hφ)
    _ = ‖F x‖ := hnorm

theorem Stable.symmetric {p q : ℂ[X]} {ε R : ℝ} (h : Stable n p q ε)
    (he : 0 ≤ ε) (hr : 0 < R) (F : (Fin (n+1) → ℝ) →ₗ[ℝ] E) (sym : Symmetric F) :
    ‖F (fun i => wt R (q-p) i.val)‖ ≤ ε * ‖F (fun i => wt R p i.val)‖ := by
  rw [← Real.norm_of_nonneg he,← norm_smul,← map_smul]
  apply symmetric_dominance _ sym _ _ (fun i => mul_nonneg he (pos hr _ _)) (fun i => pos hr _ _)
  intro t ht
  change (∑ i : Fin (n+1), max (wt R (q-p) i.val-t) 0) ≤
    ∑ i : Fin (n+1), max (ε*wt R p i.val-t) 0
  rw [Fin.sum_univ_eq_sum_range (fun i => max (wt R (q-p) i-t) 0),
      Fin.sum_univ_eq_sum_range (fun i => max (ε*wt R p i-t) 0)]
  exact h _ hr _ ht

end CertifiedRoots.AllRoots
