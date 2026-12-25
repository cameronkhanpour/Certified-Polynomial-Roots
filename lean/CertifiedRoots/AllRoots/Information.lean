import CertifiedRoots.AllRoots.Normalization
import CertifiedRoots.AllRoots.Certificates
import CertifiedRoots.AllRoots.Largest
import CertifiedRoots.DyadicRecovery.Convolution

/-! The least all-scale multiplier inferable from a single envelope budget.
The perturbation with every non-leading entry at its upper bound realizes
all the numerators at once. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Information
open Finset Polynomial DyadicRecovery.Rows Tropical
variable {n k : ℕ} {p q : ℂ[X]} {K R : ℝ}

def clipped (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  DyadicRecovery.model (fun i => if i < n then (envelope n p i : ℂ) else 0) n

lemma norm_clipped {i : ℕ} (hi : i ≤ n) (p : ℂ[X]) :
    ‖(clipped n p).coeff i‖ = if i < n then envelope n p i else 0 := by
  rw [clipped,DyadicRecovery.Graeffe.model_coeff _ (mem_range.mpr (Nat.lt_succ_of_le hi))]
  split
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ((norm_nonneg _).trans (under hi p))]
  · simp

lemma lead (n : ℕ) (p : ℂ[X]) : (p+clipped n p).coeff n = p.coeff n := by
  have h := norm_clipped (le_refl n) p
  simp only [lt_self_iff_false,ite_false,norm_eq_zero] at h
  simp [h]

lemma coarse (n : ℕ) (p : ℂ[X]) : Stable n p (p+clipped n p) n := by
  rw [← mul_one (n:ℝ)]
  apply universal zero_le_one (lead n p)
  intro r hr i hi
  obtain ⟨j,hj,hmax⟩ := exists_max_image (range (n+1)) (wt r p) ⟨0,by simp⟩
  refine ⟨j,Nat.le_of_lt_succ (mem_range.mp hj),?_⟩
  rw [add_sub_cancel_left,wt,norm_clipped hi.le,ite_eq_left hi,one_mul]
  exact ((le_div_iff₀ (pow_pos hr i)).mp (height_le hi.le p (member _ _ _ hr))).trans
    (largest_le _ fun j hj => hmax j (mem_range.mpr (Nat.lt_succ_of_le hj)))

def best (n k : ℕ) (p : ℂ[X]) (R : ℝ) (a : Finset ℕ) : Prop :=
  a ⊆ range (n+1) ∧ a.card = k ∧
  ∀ b ⊆ range (n+1), b.card = k → ∑ i ∈ b, wt R p i ≤ ∑ i ∈ a, wt R p i

lemma exists_best (hk : k ≤ n+1) (p : ℂ[X]) (R : ℝ) :
    ∃ a, best n k p R a := by
  obtain ⟨a,ha,hm⟩ := exists_max_image ((range (n+1)).powersetCard k)
    (fun a => ∑ i ∈ a, wt R p i) ⟨range k,mem_powersetCard.mpr ⟨range_mono hk,card_range k⟩⟩
  exact ⟨a,(mem_powersetCard.mp ha).1,(mem_powersetCard.mp ha).2,
    fun b hb e => hm b (mem_powersetCard.mpr ⟨hb,e⟩)⟩

lemma denominator (h0 : p.coeff 0 ≠ 0) (hr : 0 < R) (hk : 0 < k) (hu : k ≤ n+1)
    {a : Finset ℕ} (ha : best n k p R a) : 0 < ∑ i ∈ a, wt R p i := by
  have z : 0 < wt R p 0 := by simpa [wt] using norm_pos_iff.mpr h0
  exact z.trans_le ((single_le_sum (f:=wt R p) (fun i _ => pos hr p i)
    (mem_range.mpr hk)).trans (ha.2.2 _ (range_mono hu) (card_range _)))

def ratios (n : ℕ) (p : ℂ[X]) := {z : ℝ | ∃ R, 0 < R ∧ ∃ k, 0 < k ∧ k ≤ n+1 ∧
  ∃ a b, best n k p R a ∧ best n k (clipped n p) R b ∧
    z = (∑ i ∈ b, wt R (clipped n p) i) / (∑ i ∈ a, wt R p i)}

def valid (n : ℕ) (p : ℂ[X]) (K : ℝ) := 0 ≤ K ∧
  ∀ q : ℂ[X], ∀ E : ℝ, 0 ≤ E → q.coeff n = p.coeff n →
    (∀ i ≤ n, ‖(q-p).coeff i‖ ≤ E * envelope n p i) → Stable n p q (E*K)

lemma upper (h0 : p.coeff 0 ≠ 0) (hK : 0 ≤ K)
    (h : Stable n p (p+clipped n p) K) : K ∈ upperBounds (ratios n p) := by
  rintro _ ⟨R,hr,k,hk,hu,a,b,ha,hb,rfl⟩
  obtain ⟨s,hs,he,_,le⟩ := h.largest hK hr hu
  have bound := le b hb.1 hb.2.1
  rw [add_sub_cancel_left] at bound
  exact (div_le_iff₀ (denominator h0 hr hk hu ha)).mpr
    (bound.trans (mul_le_mul_of_nonneg_left (ha.2.2 s hs he) hK))

theorem least (n : ℕ) (h0 : p.coeff 0 ≠ 0) :
    IsLeast {K | valid n p K} (sSup (ratios n p)) := by
  have bdd : BddAbove (ratios n p) := ⟨_,upper h0 (Nat.cast_nonneg _) (coarse n p)⟩
  have hn : 1 ≤ n+1 := by omega
  obtain ⟨u,hu⟩ := exists_best hn p 1
  obtain ⟨v,hv⟩ := exists_best hn (clipped n p) 1
  have m : _ ∈ ratios n p := ⟨1,one_pos,1,one_pos,hn,u,v,hu,hv,rfl⟩
  have nn : 0 ≤ sSup (ratios n p) :=
    (div_nonneg (sum_nonneg fun i _ => pos one_pos _ i)
      (denominator h0 one_pos one_pos hn hu).le).trans (le_csSup bdd m)
  refine ⟨⟨nn,?_⟩,?_⟩
  · intro q E he hlead h
    apply of_subsets
    intro R hr s hs
    have hu' : s.card ≤ n+1 := (card_le_card hs).trans_eq (card_range _)
    rcases s.eq_empty_or_nonempty with rfl|ne
    · exact ⟨∅,empty_subset _,rfl,by simp⟩
    obtain ⟨a,ha⟩ := exists_best hu' p R
    obtain ⟨b,hb⟩ := exists_best hu' (clipped n p) R
    have hk := card_pos.mpr ne
    have high := (div_le_iff₀ (denominator h0 hr hk hu' ha)).mp
      (le_csSup bdd (show _ ∈ ratios n p from ⟨R,hr,s.card,hk,hu',a,b,ha,hb,rfl⟩))
    refine ⟨a,ha.1,ha.2.1,?_⟩
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hb.2.2 s hs rfl).trans high) he)
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have le := Nat.le_of_lt_succ (mem_range.mp (hs hi))
    rw [wt,wt,norm_clipped le,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_pos hr i).le
    rcases le.eq_or_lt with rfl|lt
    · simp [hlead]
    · rw [ite_eq_left lt]; exact h i le
  · intro K hK
    obtain ⟨hK,hh⟩ := (show valid n p K from hK)
    refine csSup_le ⟨_,m⟩ (upper h0 hK ?_)
    rw [← one_mul K]
    apply hh _ 1 zero_le_one (lead n p)
    intro i hi
    rw [add_sub_cancel_left,norm_clipped hi,one_mul]
    split
    · exact le_rfl
    · exact (norm_nonneg _).trans (under hi p)

end CertifiedRoots.AllRoots.Information
