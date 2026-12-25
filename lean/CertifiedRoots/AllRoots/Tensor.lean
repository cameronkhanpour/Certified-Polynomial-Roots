import CertifiedRoots.AllRoots.Largest
import CertifiedRoots.AllRoots.Certificates
import CertifiedRoots.DyadicRecovery.LiftBlocks
import CertifiedRoots.BoundsScalar

/-! The strided product argument. Both tensor axes are treated at
the same threshold after multiplying by the fixed slice weight.
Padding is removed before the final displacements are charged. -/
noncomputable section
namespace CertifiedRoots.AllRoots
open Finset Polynomial DyadicRecovery.Rows
variable {n s r q : ℕ} {p f g h F G H : ℂ[X]} {ε δ R t : ℝ}

private lemma add_weight (a b : ℂ[X]) (hR : 0 < R) (u : Finset ℕ) :
    ∑ i ∈ u, wt R a i ≤ ∑ i ∈ u, wt R b i + ∑ i ∈ u, wt R (a-b) i := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [wt,wt,wt,coeff_sub,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hR.le _)
  simpa [add_comm] using norm_add_le (b.coeff i) (a.coeff i - b.coeff i)

theorem Stable.chain (a : Stable n p f ε) (b : Stable n f g δ)
    (he : 0 ≤ ε) (hd : 0 ≤ δ) :
    Stable n p g ((1+ε)*(1+δ)-1) := by
  apply of_subsets
  intro R hr u hu
  have hk : u.card ≤ n+1 := by simpa using card_le_card hu
  obtain ⟨l,hl,el,best,pay⟩ := a.largest he hr hk
  obtain ⟨m,hm,em,_,paid⟩ := b.largest hd hr hk
  refine ⟨l,hl,el,?_⟩
  have h1 := add_weight (g-p) (f-p) hr u
  rw [sub_sub_sub_cancel_right] at h1
  have h2 := (add_weight f p hr m).trans (add_le_add (best m hm em) (pay m hm em))
  exact (h1.trans (add_le_add (pay u hu rfl)
    ((paid u hu rfl).trans (mul_le_mul_of_nonneg_left h2 hd)))).trans_eq (by ring)

lemma Stable.slice (a : Stable n p f ε) (hr : 0 < R) (ht : 0 ≤ t)
    {w : ℝ} (hw : 0 ≤ w) :
    excess n (fun i => w*wt R (f-p) i) t ≤ excess n (fun i => ε*(w*wt R p i)) t := by
  rcases hw.eq_or_lt with h|h
  · simp [← h]
  have h' := mul_le_mul_of_nonneg_left (a R hr (t/w) (by positivity)) hw
  unfold excess at *
  simp only [mul_sum,mul_max_of_nonneg _ _ hw,mul_sub,mul_div_cancel₀ _ h.ne',mul_zero] at h'
  simpa only [mul_left_comm w ε] using h'

theorem Stable.scale (a : Stable n p f ε) (z : ℂ) : Stable n (C z*p) (C z*f) ε := by
  intro R hr t ht
  rw [← mul_sub]
  simpa only [excess,wt,coeff_C_mul,norm_mul,mul_assoc] using a.slice hr ht (norm_nonneg z)

private lemma extend (hn : n < s) (hd : f.natDegree ≤ n) (R w : ℝ) (ht : 0 ≤ t) :
    excess n (fun i => w*wt R f i) t = ∑ i ∈ range s, max (w*wt R f i-t) 0 := by
  apply sum_subset (range_mono hn)
  intro i _ hi
  have lt : f.natDegree < i := by rw [mem_range] at hi; omega
  simp [wt,coeff_eq_zero_of_natDegree_lt lt,ht]

private lemma split_sum (s d : ℕ) (v : ℕ → ℝ) :
    ∑ i ∈ range (s*d), v i = ∑ j ∈ range d, ∑ i ∈ range s, v (s*j+i) := by
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

private lemma grid (hr : r < s) (hf : f.natDegree ≤ r) (hg : g.natDegree ≤ q)
    (R w : ℝ) (ht : 0 ≤ t) :
    excess (s*q+r) (fun i => w*wt R (expand ℂ s g*f) i) t =
      ∑ j ∈ range (q+1), ∑ i ∈ range (r+1),
        max (w*(wt (R^s) g j * wt R f i)-t) 0 := by
  have deg : (expand ℂ s g*f).natDegree ≤ s*q+r := by
    apply natDegree_mul_le.trans
    rw [natDegree_expand,mul_comm]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hg) hf
  rw [extend (show s*q+r < s*(q+1) by rw [Nat.mul_succ]; omega) deg R w ht, split_sum]
  refine sum_congr rfl fun j _ => ?_
  have eq (i : ℕ) (hi : i ∈ range s) :
      wt R (expand ℂ s g*f) (s*j+i) = wt (R^s) g j * wt R f i := by
    simp only [wt,DyadicRecovery.LiftBlocks.one_slot (show 0 < s by omega) (hf.trans_lt hr) g j i
      (mem_range.mp hi),norm_mul,pow_add,pow_mul]
    ring
  refine (sum_congr rfl (g:=fun i => max (w*(wt (R^s) g j * wt R f i)-t) 0)
    (fun i hi => by rw [eq i hi])).trans ?_
  symm
  apply sum_subset (range_mono hr)
  intro i _ hi
  have lt : f.natDegree < i := by rw [mem_range] at hi; omega
  simp [wt,coeff_eq_zero_of_natDegree_lt lt,ht]

theorem Stable.tensor (a : Stable r f F ε) (b : Stable q g G δ)
    (he : 0 ≤ ε) (hd : 0 ≤ δ) (hr : r < s)
    (hf : f.natDegree ≤ r) (hF : F.natDegree ≤ r)
    (hg : g.natDegree ≤ q) (hG : G.natDegree ≤ q) :
    Stable (s*q+r) (expand ℂ s g*f) (expand ℂ s G*F) ((1+ε)*(1+δ)-1) := by
  refine Stable.chain (f:=expand ℂ s g*F) ?_ ?_ he hd
  · intro R hR t ht
    rw [← mul_sub]
    have deg := (natDegree_sub_le (p:=F) (q:=f)).trans (max_le hF hf)
    have eq := grid hr deg hg R 1 ht
    simp only [one_mul] at eq
    rw [eq,grid hr hf hg R ε ht]
    exact sum_le_sum fun j _ => a.slice hR ht (pos (pow_pos hR _) g j)
  · intro R hR t ht
    rw [← sub_mul,← map_sub]
    have deg := (natDegree_sub_le (p:=G) (q:=g)).trans (max_le hG hg)
    have eq := grid hr hF deg R 1 ht
    simp only [one_mul] at eq
    rw [eq,grid hr hF hg R δ ht,sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    simpa only [excess,mul_comm (wt R F i)] using b.slice (pow_pos hR s) ht (pos hR F i)

end CertifiedRoots.AllRoots
