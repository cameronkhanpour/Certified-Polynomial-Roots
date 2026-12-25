import CertifiedRoots.DyadicRecovery.Transfer
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# From error on an equally spaced grid to global coefficient error

This is the exact Fourier part of the whole-list check. It accounts for
the average and RMS used on the same error field. In particular a grid
of n sites suffices for the difference of two monic degree-n products.
-/

namespace CertifiedRoots.DyadicRecovery.Fourier

open Finset Polynomial ComplexConjugate

noncomputable def grid (m : ℕ) (ω : ℂ) (a : ℕ → ℂ) (t : ℕ) :=
  ∑ k ∈ range m, a k * (ω^k)^t

variable {m : ℕ} {ω : ℂ}

private lemma unit_product (z : ℂ) (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; norm_num

lemma orthogonal (hm : 0 < m) (hω : IsPrimitiveRoot ω m) {i j : ℕ}
    (hi : i < m) (hj : j < m) :
    (∑ t ∈ range m, (ω^i)^t * conj ((ω^j)^t)) = if i=j then (m:ℂ) else 0 := by
  have hu := unit_product (ω^j) (by rw [norm_pow, hω.norm'_eq_one hm.ne', one_pow])
  simp_rw [map_pow, ← mul_pow]
  by_cases he : i = j
  · subst i
    rw [map_pow] at hu
    simp [hu]
  rw [ite_eq_right he]
  let a := ω^i * conj (ω^j)
  have ha : a ≠ 1 := by
    intro h
    have heq : a * ω^j = ω^i := by
      unfold a
      rw [mul_assoc, mul_comm (conj _), hu, mul_one]
    rw [h, one_mul] at heq
    exact he (hω.pow_inj hi hj heq.symm)
  have hp : a^m = 1 := by
    unfold a
    rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm i m, mul_comm j m, pow_mul,
      pow_mul, hω.pow_eq_one, one_pow, one_pow, map_one, one_mul]
  have h := geom_sum_mul a m
  rw [hp, sub_self] at h
  simpa only [a, map_pow] using (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr ha)

theorem recover (hm : 0 < m) (hω : IsPrimitiveRoot ω m)
    (a : ℕ → ℂ) {j : ℕ} (hj : j < m) :
    (∑ t ∈ range m, grid m ω a t * conj ((ω^j)^t)) = (m:ℂ)*a j := by
  unfold grid
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single_of_mem j (mem_range.mpr hj)]
  · rw [← Finset.mul_sum, orthogonal hm hω hj hj, ite_eq_left rfl, mul_comm]
  intro i hi he
  rw [← Finset.mul_sum, orthogonal hm hω (mem_range.mp hi) hj, ite_eq_right he, mul_zero]

theorem parseval (hm : 0 < m) (hω : IsPrimitiveRoot ω m) (a : ℕ → ℂ) :
    (∑ t ∈ range m, ‖grid m ω a t‖^2) = (m:ℝ)*∑ k ∈ range m, ‖a k‖^2 := by
  have he : (∑ t ∈ range m, grid m ω a t * conj (grid m ω a t)) =
      ∑ k ∈ range m, (m:ℂ)*(a k*conj (a k)) := by
    calc
      _ = ∑ t ∈ range m, ∑ k ∈ range m, grid m ω a t * conj ((ω^k)^t) * conj (a k) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [show conj (grid m ω a t) = ∑ k ∈ range m, conj (a k*(ω^k)^t) by
          unfold grid; rw [map_sum]]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul]; ring
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← Finset.sum_mul, recover hm hω a (mem_range.mp hk), mul_assoc]
  apply Complex.ofReal_injective
  rw [Finset.mul_sum]
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.mul_conj, Complex.normSq_eq_norm_sq] using he

/-- The pointwise allowances can be different at every angular site. -/
theorem grid_bounds (hm : 0 < m) (hω : IsPrimitiveRoot ω m)
    (a : ℕ → ℂ) (e : ℕ → ℝ) (he : ∀ t < m, ‖grid m ω a t‖ ≤ e t) :
    (∀ k < m, (m:ℝ)*‖a k‖ ≤ ∑ t ∈ range m, e t) ∧
    (m:ℝ)*(∑ k ∈ range m, ‖a k‖^2) ≤ ∑ t ∈ range m, e t^2 := by
  constructor
  · intro k hk
    rw [← Complex.norm_natCast m, ← norm_mul, ← recover hm hω a hk]
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun t ht => ?_)
    rw [norm_mul, RCLike.norm_conj, norm_pow, norm_pow, hω.norm'_eq_one hm.ne',
      one_pow, one_pow, mul_one]
    exact he t (mem_range.mp ht)
  · rw [← parseval hm hω a]
    exact Finset.sum_le_sum fun t ht =>
      pow_le_pow_left₀ (norm_nonneg _) (he t (mem_range.mp ht)) _

lemma eval_grid (p : ℂ[X]) (hp : p.natDegree < m) (ω : ℂ) (t : ℕ) :
    grid m ω p.coeff t = p.eval (ω^t) := by
  rw [eval_eq_sum_range' hp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_mul, ← pow_mul, mul_comm j t]

lemma tail_degree {p q : ℂ[X]} {n : ℕ}
    (hn : 0 < n) (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (hc : p.coeff n = q.coeff n) : (p-q).natDegree < n := by
  have h : (p-q).natDegree ≤ n-1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_sub]
    by_cases he : n = j
    · rw [← he,hc, sub_self]
    rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j),
      coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < j), sub_zero]
  omega

/-- Last convolution error is separate. No degree factor appears in
the inherited coefficient 2-norm. A leading-coefficient match is
enough even when m = n. -/
theorem product_bounds {n : ℕ} (hn : 0 < n) (hnm : n ≤ m) (hω : IsPrimitiveRoot ω m)
    (p q c : ℂ[X]) (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (hc : p.coeff n = q.coeff n) (e : ℕ → ℝ)
    (he : ∀ t < m, ‖p.eval (ω^t)-q.eval (ω^t)‖ ≤ e t)
    {ℓ : ℝ} (hl : two n (q-c) ≤ ℓ) :
    (∀ k ≤ n, ‖(p-c).coeff k‖ ≤ (∑ t ∈ range m, e t)/m+ℓ) ∧
    two n (p-c) ≤ Real.sqrt ((∑ t ∈ range m, e t^2)/m)+ℓ := by
  have hm := hn.trans_le hnm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hd := tail_degree hn hp hq hc
  have hg (t : ℕ) (ht : t < m) : ‖grid m ω (p-q).coeff t‖ ≤ e t := by
    rw [eval_grid _ (hd.trans_le hnm), eval_sub]
    exact he t ht
  obtain ⟨hcoeff,hsq⟩ := grid_bounds hm hω _ _ hg
  have hsum : (∑ k ∈ range (n+1), ‖(p-q).coeff k‖^2) =
      ∑ k ∈ range m, ‖(p-q).coeff k‖^2 := by
    by_cases h : n = m
    · rw [h, Finset.sum_range_succ, coeff_eq_zero_of_natDegree_lt (h ▸ hd)]
      simp
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro k _ hk
    simp only [mem_range] at hk
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (p-q).natDegree < k)]
    simp
  rw [show p-c = (p-q)+(q-c) by ring]
  constructor
  · intro k hk
    have hb : ‖(p-q).coeff k‖ ≤ (∑ t ∈ range m, e t)/m := by
      rw [le_div_iff₀ hm', mul_comm]
      by_cases h : k < m
      · exact hcoeff k h
      rw [coeff_eq_zero_of_natDegree_lt (by omega : (p-q).natDegree < k),
        norm_zero, mul_zero]
      exact Finset.sum_nonneg fun t ht => (norm_nonneg _).trans (he t (mem_range.mp ht))
    have hl' : ‖(q-c).coeff k‖ ≤ two n (q-c) := by
      have hx := Finset.single_le_sum (f := fun j => ‖(q-c).coeff j‖^2)
        (fun j _ => sq_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hk))
      rw [← two_sq] at hx
      nlinarith [two_nonneg n (q-c)]
    rw [coeff_add]
    exact (norm_add_le ..).trans (add_le_add hb (hl'.trans hl))
  · refine (two_add n _ _).trans (add_le_add ?_ hl)
    unfold two
    apply Real.sqrt_le_sqrt
    rw [hsum, le_div_iff₀ hm', mul_comm]
    exact hsq

end CertifiedRoots.DyadicRecovery.Fourier
