import CertifiedRoots.DyadicRecovery.Sector

/-!
# A lower bound on the explicit dyadic output

An unsigned mantissa may be followed by any binary exponent. In the
interval (1/4,1) only a negative exponent is possible. The theorem
also allows non-dyadic lists. It counts entries that cannot have a
short dyadic representation in either coordinate.
-/

namespace CertifiedRoots.DyadicRecovery.Spread

open Polynomial Finset FastStage2
noncomputable section

def short (k : ℕ) (x : ℝ) : Prop :=
  ∃ m t : ℕ, m < 2^k ∧ x = (m:ℝ)/2^t

def bin (k t : ℕ) : Finset ℝ :=
  (Ico (2^k) (2^(k+1) : ℕ)).image fun (m : ℕ) => (m:ℝ)/2^t

def dictionary (k : ℕ) : Finset ℝ := bin k (k+1) ∪ bin k (k+2)

lemma dictionary_card (k : ℕ) : (dictionary k).card ≤ 2^(k+1) := by
  have small (t : ℕ) : (bin k t).card ≤ 2^k := by
    refine card_image_le.trans ?_
    rw [Nat.card_Ico,pow_succ]
    omega
  exact (card_union_le _ _).trans ((Nat.add_le_add (small _) (small _)).trans_eq
    (by rw [pow_succ]; omega))

lemma pad {k : ℕ} {x : ℝ} (hx : 0 < x) (h : short (k+1) x) :
    ∃ m t : ℕ, 2^k ≤ m ∧ m < 2^(k+1) ∧ x = (m:ℝ)/2^t := by
  obtain ⟨a,b,ha,rfl⟩ := h
  have h₀ : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
  have hs : 0 < a.size := Nat.lt_size.mpr (by norm_num; omega)
  have hs' := Nat.size_le.mpr ha
  let d := k+1-a.size
  refine ⟨a*2^d,b+d,?_,?_,?_⟩
  · have hl : 2^(a.size-1) ≤ a := Nat.lt_size.mp (by omega)
    have hu := Nat.mul_le_mul_right (2^d) hl
    rwa [← pow_add,show a.size-1+d = k by unfold d; omega] at hu
  · have hu := Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self a) (by positivity : 0 < 2^d)
    rwa [← pow_add,show a.size+d = k+1 by unfold d; omega] at hu
  · push_cast
    rw [pow_add]
    field_simp

lemma in_dictionary {k : ℕ} {x : ℝ} (hx : middle x) (h : short (k+1) x) :
    x ∈ dictionary k := by
  obtain ⟨m,t,hl,hu,rfl⟩ := pad (by linarith [hx.1]) h
  obtain ⟨lo,hi⟩ := hx
  have ht : k < t := by
    by_contra! hp
    have hm : 2^t ≤ m := (Nat.pow_le_pow_right (by decide) hp).trans hl
    exact hi.not_ge ((one_le_div (by positivity)).mpr (by exact_mod_cast hm))
  have ht' : t < k+3 := by
    by_contra! hp
    have hm : 4*m ≤ 2^t := by
      refine le_trans ?_ (Nat.pow_le_pow_right (by decide) hp)
      rw [show k+3 = k+1+2 by omega,pow_add 2 (k+1) 2]
      omega
    have he : 4*(m:ℝ) ≤ 2^t := by exact_mod_cast hm
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)] at lo
    linarith
  have hm : (m:ℝ)/2^t ∈ bin k t := mem_image.mpr ⟨m,mem_Ico.mpr ⟨hl,hu⟩,rfl⟩
  rcases (show t=k+1 ∨ t=k+2 by omega) with rfl|rfl
  · exact mem_union_left _ hm
  · exact mem_union_right _ hm

variable {n : ℕ}

def error (r : Fin n → ℂ) : ℂ[X] := prodPoly 1 r-(X^n-1)

lemma degree (hn : 0 < n) (r : Fin n → ℂ) : (error r).natDegree < n := by
  have hd : (prodPoly 1 r).natDegree = n := by simp [prodPoly]
  have hp : (X^n-1 : ℂ[X]).natDegree = n := by
    simpa using natDegree_X_pow_sub_C (n:=n) (1:ℂ)
  have hm : (prodPoly 1 r).Monic := by
    simpa [prodPoly] using monic_prod_X_sub_C r univ
  have ha : (prodPoly 1 r).coeff n = 1 := by
    simpa only [leadingCoeff,hd] using (show (prodPoly 1 r).leadingCoeff = 1 from hm)
  have hb : (X^n-1 : ℂ[X]).coeff n = 1 := by
    simpa only [leadingCoeff,hp] using
      (show (X^n-1 : ℂ[X]).leadingCoeff = 1 from monic_X_pow_sub_one hn.ne')
  exact Fourier.tail_degree hn hd.le hp.le (ha.trans hb.symm)

lemma listed (r : Fin n → ℂ) (z : ℂ) (h : z^n-1+(error r).eval z = 0) :
    ∃ i, r i = z := by
  have he : (prodPoly 1 r).eval z = 0 := by
    rw [error,eval_sub,eval_sub,eval_pow,eval_X,eval_one] at h
    linear_combination h
  simp only [prodPoly,eval_mul,eval_C,one_mul,eval_prod,eval_sub,eval_X] at he
  obtain ⟨i,_,h₀⟩ := Finset.prod_eq_zero_iff.mp he
  exact ⟨i,(sub_eq_zero.mp h₀).symm⟩

/-- Proposition B.1. Since `n.size = ⌊log₂ n⌋ + 1` for positive `n`,
excluding `short (n.size - 7)` requires at least `⌊log₂ n⌋ - 5` bits
in each coordinate. The finite set counts distinct points. -/
theorem significands (hn : 128 ≤ n) (r : Fin n → ℂ)
    {ε : ℝ} (he : 0 ≤ ε) (ht : ε ≤ 1/1024)
    (herr : (∑ k ∈ range n, ‖(error r).coeff k‖^2) ≤ 2*ε^2) :
    ∃ Z : Finset ℂ, n ≤ 32*Z.card ∧ ∀ z ∈ Z, (∃ i, r i = z) ∧
      middle z.re ∧ middle z.im ∧ ¬short (n.size-7) z.re ∧ ¬short (n.size-7) z.im := by
  let k := n.size-8
  have hs : 7 < n.size := Nat.lt_size.mpr (by omega)
  have hk : k+1 = n.size-7 := by unfold k; omega
  have hc : 64*(dictionary k).card ≤ n := by
    refine (Nat.mul_le_mul_left 64 (dictionary_card k)).trans ?_
    rw [show (64:ℕ) = 2^6 by decide,← pow_add]
    exact Nat.lt_size.mp (by unfold k; omega)
  obtain ⟨Z,hm,hz⟩ := many hn _ (degree (by omega) r) he ht herr _ _ hc hc
  refine ⟨Z,hm,?_⟩
  intro z h
  obtain ⟨hq,hx,hy,ha,hb⟩ := hz z h
  rw [← hk]
  exact ⟨listed r z hq,hx,hy,fun h => ha (in_dictionary hx h),
    fun h => hb (in_dictionary hy h)⟩

end
end CertifiedRoots.DyadicRecovery.Spread
