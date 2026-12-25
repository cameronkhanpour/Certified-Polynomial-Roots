import CertifiedRoots.BoundsShift
import CertifiedRoots.BoundsBlocks
import Mathlib.Tactic

/-!
# A relative perturbation estimate for a complete product of linear factors
-/

noncomputable section
namespace CertifiedRoots.Bounds.RowEnergy
open Finset
open Polynomial CertifiedRoots.Bounds.Shift
variable {Z : Type*} [DecidableEq Z]

def active (s : Finset Z) := s.powerset.erase ∅

lemma decompose {s : Finset Z} {i : Z} (hi : i ∈ s) (f : Finset Z → ℝ) :
    ∑ b ∈ s.powerset with i ∈ b, f b =
      ∑ b ∈ s.powerset with i ∉ b, f (insert i b) := by
  symm
  refine sum_bij (fun b _ => insert i b) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro b hb
    exact mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset hi (mem_powerset.mp (mem_filter.mp hb).1)), mem_insert_self _ _⟩
  · intro a ha b hb eq
    have he := congrArg (fun t : Finset Z => t.erase i) eq
    simpa only [erase_insert (mem_filter.mp ha).2,
      erase_insert (mem_filter.mp hb).2] using he
  intro b hb
  obtain ⟨hh,hb'⟩ := mem_filter.mp hb
  refine ⟨b.erase i,mem_filter.mpr ⟨mem_powerset.mpr ?_,notMem_erase _ _⟩,insert_erase hb'⟩
  exact Subset.trans (erase_subset _ _) (mem_powerset.mp hh)

lemma mark (s : Finset Z) (f : Finset Z → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ active s, f b ≤ ∑ b ∈ s.powerset, ∑ i ∈ s \ b, f (insert i b) := by
  have eq : ∑ b ∈ s.powerset, ∑ i ∈ s \ b, f (insert i b) =
      ∑ b ∈ s.powerset, ∑ i ∈ b, f b := by
    calc
      _ = ∑ b ∈ s.powerset, ∑ i ∈ s, if i ∉ b then f (insert i b) else 0 := by
          exact sum_congr rfl fun b _ => by rw [← sum_filter]; simp [filter_notMem_eq_sdiff]
      _ = ∑ i ∈ s, ∑ b ∈ s.powerset, if i ∈ b then f b else 0 := by
        rw [sum_comm]
        exact sum_congr rfl fun i hi => by rw [← sum_filter,← sum_filter,decompose hi]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro b hb
        rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (mem_powerset.mp hb)]
  rw [eq]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset (∅ : Finset Z) s.powerset)
    (fun b _ _ => sum_nonneg fun _ _ => hf b))
  apply sum_le_sum
  intro b hb
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp hb).1
  exact single_le_sum (f:=fun _ => f b) (fun _ _ => hf b) hi

lemma separate (s : Finset Z) {f : Finset Z → ℝ} :
    ∑ b ∈ active s, f b + f ∅ = ∑ b ∈ s.powerset, f b :=
  sum_erase_add _ _ (by simp)

def piece (s : Finset Z) (c : ℂ) (r : Z → ℂ) (t : ℝ) (b : Finset Z) :=
  row (c * ∏ j ∈ b, (t:ℂ)*r j) r (s\b)

lemma empty_piece (s : Finset Z) (c : ℂ) (r : Z → ℂ) (t : ℝ) :
    piece s c r t ∅ = row c r s := by simp [piece]

lemma extra (s : Finset Z) (c : ℂ) (r : Z → ℂ) (t : ℝ) {b : Finset Z} {i : Z}
    (h : i ∈ s\b) (k : ℕ) :
    ‖(piece s c r t (insert i b)).coeff k‖^2 =
       t^2 * ‖r i * (row (c * ∏ j ∈ b, (t:ℂ)*r j) r ((s\b).erase i)).coeff k‖^2 := by
  unfold piece row
  rw [prod_insert (mem_sdiff.mp h).2,sdiff_insert,coeff_C_mul,coeff_C_mul,
    show c*((t:ℂ)*r i*(∏ j ∈ b, (t:ℂ)*r j)) = (t:ℂ)*(r i*(c*∏ j ∈ b, (t:ℂ)*r j)) by ring]
  simp only [mul_assoc,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]


lemma energy_more (p : ℂ[X]) {k n : ℕ} (hk : k ≤ n) :
    k * energy k p ≤ n * energy n p :=
  mul_le_mul (by exact_mod_cast hk)
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.add_le_add_right hk 1))
      (by intros;positivity)) (by unfold energy;positivity) (by positivity)



variable [Fintype Z]

def total (s : Finset Z) (c : ℂ) (r : Z → ℂ) (t : ℝ) :=
  ∑ b ∈ s.powerset, energy s.card (piece s c r t b)

theorem all_marks (s : Finset Z) (c : ℂ) (r : Z → ℂ) (t : ℝ) (k : ℕ) :
    ∑ b ∈ active s, ‖(piece s c r t b).coeff k‖^2 ≤
    (s.card:ℝ) * t^2 * total s c r t := by
  refine (mark s _ (by intros;positivity)).trans ?_
  rw [total,Finset.mul_sum]
  apply sum_le_sum
  intro b _
  rw [sum_congr rfl (fun i hi => extra s c r t hi k),← Finset.mul_sum]
  have h := (sensitivities (c*∏ j ∈ b, (t:ℂ)*r j) r (s\b) k).trans
    (energy_more _ (card_le_card (sdiff_subset (s:=s) (t:=b))))
  rw [mul_comm (s.card:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

lemma total_bound (s : Finset Z) (c : ℂ) (r : Z → ℂ) {t : ℝ}
    (ht : (s.card:ℝ)*(s.card+1)*t^2 ≤ 1/2) :
    total s c r t ≤ 2*energy s.card (row c r s) := by
  have h1 : total s c r t =
      ∑ b ∈ active s, energy s.card (piece s c r t b) + energy s.card (row c r s) := by
    have h := separate s (f:=fun b => energy s.card (piece s c r t b))
    rw [empty_piece] at h
    exact h.symm
  have h2 : ∑ b ∈ active s, energy s.card (piece s c r t b) ≤
      ((s.card:ℝ)+1) * (s.card * t^2 * total s c r t) := by
    unfold energy
    rw [sum_comm]
    refine (sum_le_sum (fun i _ => all_marks s c r t i)).trans_eq ?_
    simp
  have h3 : 0 ≤ total s c r t := by unfold total energy; positivity
  linarith [mul_le_mul_of_nonneg_right ht h3]

theorem square_bound (s : Finset Z) (c : ℂ) (r : Z → ℂ) {t : ℝ}
    (ht : (s.card:ℝ)*(s.card+1)*t^2 ≤ 1/2) (k : ℕ) :
    ∑ b ∈ active s, ‖(piece s c r t b).coeff k‖^2 ≤
      s.card * t^2 * (2*energy s.card (row c r s)) :=
  (all_marks s c r t k).trans
    (mul_le_mul_of_nonneg_left (total_bound s c r ht) (by positivity))

omit [Fintype Z] in
theorem weight_bound (s : Finset Z) (v : Z → ℂ) (hv : (∑ i ∈ s, ‖v i‖^2) ≤ 1/2) :
    ∑ b ∈ active s, ‖∏ i ∈ b, v i‖^2 ≤ 2*∑ i ∈ s, ‖v i‖^2 := by
  let w (b : Finset Z) := ‖∏ i ∈ b, v i‖^2
  have h : ∑ b ∈ active s, w b ≤
      (∑ i ∈ s, ‖v i‖^2) * ∑ b ∈ s.powerset, w b := by
    refine (mark s w (fun b => sq_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro b _
    rw [sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (sdiff_subset (t:=b)) (by unfold w; intros; positivity))
    exact le_of_eq (sum_congr rfl fun i hi => by
      unfold w
      rw [prod_insert (mem_sdiff.mp hi).2,norm_mul,mul_pow])
  rw [←separate] at h
  have h0 : w ∅ = 1 := by simp [w]
  have hn : 0 ≤ ∑ b ∈ active s, w b := sum_nonneg fun _ _ => sq_nonneg _
  rw [h0] at h
  change ∑ b ∈ active s, w b ≤ _
  linarith [mul_le_mul_of_nonneg_right hv hn]



omit [Fintype Z] in
lemma expansion (s : Finset Z) (c : ℂ) (r v : Z → ℂ) (t : ℝ) (k : ℕ) :
    (row c (fun i => (1-(t:ℂ)*v i)*r i) s).coeff k - (row c r s).coeff k =
       ∑ b ∈ active s, (∏ i ∈ b, v i) * (piece s c r t b).coeff k := by
  let g (i : Z) := X-C (r i)
  have h (i : Z) : X-C ((1-(t:ℂ)*v i)*r i) = C (v i * (t*r i)) + g i := by
    simp only [g,map_mul,map_sub,map_one]
    ring
  have eq : row c (fun i => (1-(t:ℂ)*v i)*r i) s =
      ∑ b ∈ s.powerset, C (∏ i ∈ b, v i) * piece s c r t b := by
    rw [row]
    simp only [h]
    rw [Finset.prod_add, Finset.mul_sum]
    apply sum_congr rfl
    intro b _
    unfold piece row g
    simp only [map_mul,map_prod,prod_mul_distrib]
    ring
  rw [eq,finsetSum_coeff,← sum_erase_add _ _ (show ∅ ∈ s.powerset by simp)]
  simp only [coeff_C_mul,prod_empty,one_mul,empty_piece,add_sub_cancel_right]
  rfl

theorem estimate (s : Finset Z) (c : ℂ) (r v : Z → ℂ) {t : ℝ}
    (ht : (s.card:ℝ)*(s.card+1)*t^2 ≤ 1/2)
    (hv : (∑ i ∈ s, ‖v i‖^2) ≤ 1/2) (k : ℕ) :
    ‖(row c (fun i => (1-(t:ℂ)*v i)*r i) s).coeff k - (row c r s).coeff k‖^2 ≤
      4*s.card*t^2 * (∑ i ∈ s, ‖v i‖^2) * energy s.card (row c r s) := by
  rw [expansion]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  refine (sum_mul_sq_le_sq_mul_sq (active s) _ _).trans ?_
  refine (mul_le_mul (weight_bound s v hv) (square_bound s c r ht k)
    (by positivity) (by positivity)).trans_eq ?_
  ring

def cost (s : Finset Z) (d : Z → ℂ) := ∑ i ∈ s, ‖d i‖^2

theorem transfer (s : Finset Z) (c : ℂ) (r d : Z → ℂ)
    (hd : 4*(s.card:ℝ)*(s.card+1)*cost s d ≤ 1) (k : ℕ) :
    ‖(row c (fun i => (1+d i)*r i) s).coeff k - (row c r s).coeff k‖^2 ≤
      4*s.card*cost s d*energy s.card (row c r s) := by
  by_cases hs : s = ∅
  · simp [hs,row]
  have hn : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
  let t := Real.sqrt (1 / (2 * (s.card:ℝ)*(s.card+1)))
  have ht : 0 < t := by unfold t;positivity
  have ht' : t^2 = 1 / (2 * (s.card:ℝ)*(s.card+1)) := Real.sq_sqrt (by positivity)
  have ht'' : (s.card:ℝ)*(s.card+1)*t^2 ≤ 1/2 := by rw [ht']; field_simp; linarith
  let v i := -d i / (t:ℂ)
  have E : (∑ i ∈ s, ‖v i‖^2) = cost s d / t^2 := by
    simp only [v,norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,div_pow,sq_abs,
      cost,Finset.sum_div]
  have hv : (∑ i ∈ s, ‖v i‖^2) ≤ 1/2 := by
    rw [E,ht',one_div,div_inv_eq_mul]
    linarith
  have h := estimate s c r v ht'' hv k
  have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [E,v,mul_div_cancel₀ _ ht0,sub_neg_eq_add] at h
  refine h.trans_eq ?_
  field_simp



open CertifiedRoots.DyadicRecovery

omit [Fintype Z] in
lemma scale_coeff (s : Finset Z) (c : ℂ) (r : Z → ℂ) {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    (row (c*z^s.card) (fun i => r i/z) s).coeff k = (row c r s).coeff k * z^k := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp [row,coeff_C]
    split_ifs with h
    · simp [h]
    simp
  | @insert i s hi ih =>
    have h : row (c * z^(insert i s).card) (fun j => r j/z) (insert i s) =
        (row (c*z^s.card) (fun j => r j/z) s) * (X*C z - C (r i)) := by
      rw [remove _ _ (mem_insert_self _ _),erase_insert hi,card_insert_of_notMem hi,
        pow_succ]
      have he : C z * (X-C (r i/z)) = X*C z - C (r i) := by
        rw [mul_sub, ← map_mul,mul_div_cancel₀ _ hz,mul_comm]
      rw [← he]
      unfold row
      simp only [map_mul]
      ring
    rw [h,remove c _ (mem_insert_self _ _),erase_insert hi]
    cases k with
    | zero => simp [mul_sub,← mul_assoc,ih]
    | succ j =>
      rw [mul_sub,coeff_sub,← mul_assoc,coeff_mul_C,coeff_mul_X,coeff_mul_C,ih,ih,
        coeff_mul_X_sub_C,pow_succ]
      ring

theorem norms (s : Finset Z) (c : ℂ) (r d : Z → ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ ≤ 1)
    (hd : 4*(s.card:ℝ)*(s.card+1)*cost s d ≤ δ^2) :
    let p := row c r s
    let q := row c (fun i => (1+d i)*r i) s
    two s.card (q-p) ≤ δ * two s.card p ∧
      ∀ u : ℝ, 0 < u → peak s.card u (q-p) ≤ δ * peak s.card u p := by
  intro p q
  have h0 := hd.trans (by nlinarith : δ^2 ≤ 1)
  have hnn : 0 ≤ cost s d := by unfold cost; positivity
  have hn : 0 ≤ (s.card:ℝ) := by positivity
  constructor
  · refine (sq_le_sq₀ (two_nonneg _ _) (mul_nonneg hδ (two_nonneg _ _))).mp ?_
    rw [two_sq,mul_pow,two_sq]
    simp only [coeff_sub]
    refine (sum_le_sum (fun k _ => transfer s c r d h0 k)).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    change _ ≤ δ^2 * energy s.card p
    convert! mul_le_mul_of_nonneg_right hd (by unfold energy; positivity : 0 ≤ energy s.card p) using 1
    unfold p
    ring
  intro u hu
  have hz : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  apply peak_le
  intro k _
  refine (sq_le_sq₀ (by positivity) (mul_nonneg hδ (peak_nn _ _ _))).mp ?_
  rw [coeff_sub]
  have he := transfer s (c * (u:ℂ)^s.card) (fun i => r i/u) d h0 k
  simp only [← mul_div_assoc,scale_coeff s c _ hz,← sub_mul,norm_mul,norm_pow,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu] at he
  refine he.trans ?_
  have h2 : energy s.card (row (c*(u:ℂ)^s.card) (fun i => r i/u) s) ≤
      ((s.card:ℝ)+1) * (peak s.card u p)^2 := by
    unfold energy
    have hh (i : ℕ) (hi : i ∈ range (s.card+1)) :
        ‖(row (c*(u:ℂ)^s.card) (fun j => r j/u) s).coeff i‖^2 ≤ (peak s.card u p)^2 := by
      rw [scale_coeff s _ _ hz,norm_mul,norm_pow,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hu]
      exact pow_le_pow_left₀ (by positivity) (le_peak (Nat.le_of_lt_succ (mem_range.mp hi)) u p) _
    refine (sum_le_sum hh).trans_eq ?_
    simp
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
  rw [mul_pow]
  convert! mul_le_mul_of_nonneg_right hd (sq_nonneg (peak s.card u p)) using 1
  ring

end CertifiedRoots.Bounds.RowEnergy
