import CertifiedRoots.DyadicRecovery.Fourier
import CertifiedRoots.DyadicRecovery.Disk
import CertifiedRoots.DyadicRecovery.Separation
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Many distinct roots are unavoidable in a backward answer

Take a fixed leading coefficient and p = X^n - 1. If the Euclidean
norm of the coefficient error is small, a positive fraction of the
n unit directions have a different nearby point even though there
is no accuracy requirement on individual roots. The argument uses
only the normwise target.
-/

namespace CertifiedRoots.DyadicRecovery.Spread

open Finset Polynomial Fourier
noncomputable section

variable {n : ℕ} {ω : ℂ}

def radius (n : ℕ) : ℝ := 1/(4*n)
def slice (D : ℂ[X]) (n j k : ℕ) : ℂ :=
  D.coeff k * ((radius n:ℂ)^j * (k.choose j : ℂ))

def mass (D : ℂ[X]) (n : ℕ) (ω : ℂ) (t : ℕ) : ℝ :=
  ∑ j ∈ range n, ‖grid n ω (slice D n j) t‖

lemma weighted (D : ℂ[X]) (hn : 0 < n) (j k : ℕ) (hk : k < n) :
    ‖slice D n j k‖ ≤ ‖D.coeff k‖ * (1/4:ℝ)^j := by
  have hc : (k.choose j : ℝ) ≤ (n:ℝ)^j := by
    exact_mod_cast (Nat.choose_le_pow k j).trans (Nat.pow_le_pow_left hk.le j)
  have hm : 0 < radius n := by unfold radius; positivity
  have hh : radius n * (n:ℝ) = 1/4 := by unfold radius; field_simp
  simp only [slice,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm,
    Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left hc (pow_nonneg hm.le _)).trans_eq
    (by rw [← mul_pow,hh])

lemma mean (hn : 0 < n) (hω : IsPrimitiveRoot ω n)
    (a : ℕ → ℂ) {u : ℝ} (hu : 0 ≤ u)
    (h : (∑ k ∈ range n, ‖a k‖^2) ≤ u^2) :
    (∑ t ∈ range n, ‖grid n ω a t‖) ≤ n*u := by
  have h₁ := Real.sum_mul_le_sqrt_mul_sqrt (range n)
    (fun _ => (1:ℝ)) (fun t => ‖grid n ω a t‖)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,parseval hn hω a] at h₁
  refine h₁.trans ?_
  rw [← Real.sqrt_mul (by positivity)]
  exact (Real.sqrt_le_sqrt (show (n:ℝ)*(n*∑ k ∈ range n, ‖a k‖^2) ≤ (n*u)^2 by
    rw [mul_pow,← mul_assoc,sq (n:ℝ)]; gcongr)).trans_eq
    (Real.sqrt_sq (by positivity))

theorem total (hn : 0 < n) (hω : IsPrimitiveRoot ω n)
    (D : ℂ[X]) {ε : ℝ} (he : 0 ≤ ε)
    (hD : (∑ k ∈ range n, ‖D.coeff k‖^2) ≤ 2*ε^2) :
    (∑ t ∈ range n, mass D n ω t) ≤ 2*n*ε := by
  have h (j : ℕ) : (∑ k ∈ range n, ‖slice D n j k‖^2) ≤
      (3/2*ε*(1/4)^j)^2 := by
    calc
      _ ≤ ∑ k ∈ range n, ‖D.coeff k‖^2*((1/4)^j)^2 := by
        refine sum_le_sum fun k hk => ?_
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (weighted D hn j k (mem_range.mp hk)) _
      _ ≤ _ := by
        rw [← sum_mul,mul_pow (3/2*ε)]
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ε]) (sq_nonneg _)
  unfold mass
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ range n, n*(3/2*ε*(1/4)^j) := by
        exact sum_le_sum fun j _ => mean hn hω _ (by positivity) (h j)
    _ ≤ _ := by
      simp_rw [← mul_assoc]
      rw [← mul_sum]
      have ht := geom_sum_mul (1/4:ℝ) n
      have hb : (∑ j ∈ range n, (1/4:ℝ)^j) ≤ 4/3 := by
        linarith [show 0 ≤ (1/4:ℝ)^n by positivity]
      exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (n:ℝ)*(3/2)*ε)).trans_eq
        (by ring)

lemma expansion (D : ℂ[X]) (hD : D.natDegree < n)
    (ω : ℂ) (t : ℕ) (x : ℂ) :
    D.eval (ω^t * (1+(radius n:ℂ)*x)) =
      ∑ j ∈ range n, grid n ω (slice D n j) t * x^j := by
  rw [eval_eq_sum_range' hD]
  unfold grid
  simp_rw [Finset.sum_mul]
  rw [sum_comm (s:=range n) (t:=range n)]
  refine sum_congr rfl fun k hk => ?_
  have h : ∑ j ∈ range n, ((radius n:ℂ)*x)^j * (1:ℂ)^(k-j) * (k.choose j:ℂ) =
      (1+(radius n:ℂ)*x)^k := by
    have ht := padded_binomial ((radius n:ℂ)*x) 1
      (show k ≤ n-1 by have := mem_range.mp hk; omega)
    rwa [Nat.sub_add_cancel (show 1 ≤ n by omega),add_comm _ (1:ℂ)] at ht
  rw [mul_pow,← h,← mul_assoc,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [slice,one_pow,mul_pow,← pow_mul,← pow_mul,mul_comm t k]
  ring

lemma boundary (D : ℂ[X]) (hD : D.natDegree < n) (ω : ℂ) (t : ℕ)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖D.eval (ω^t*(1+(radius n:ℂ)*z))‖ ≤ mass D n ω t := by
  rw [expansion D hD]
  refine (norm_sum_le ..).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul,norm_pow,hz,one_pow,mul_one]

lemma near (hn : 0 < n) (hω : IsPrimitiveRoot ω n)
    (D : ℂ[X]) (hD : D.natDegree < n) (t : ℕ)
    (h : mass D n ω t < 1/6) :
    ∃ z : ℂ, ‖z-ω^t‖ < radius n ∧ z^n-1+D.eval z = 0 := by
  let U : ℂ[X] := C (ω^t)*(1+C (radius n:ℂ)*X)
  let P := (X^n-1+D).comp U
  have hr : 0 < radius n := by unfold radius; positivity
  have hnr : (n:ℝ) * radius n = 1/4 := by unfold radius; field_simp
  have e (z : ℂ) : U.eval z = ω^t*(1+(radius n:ℂ)*z) := by simp [U]
  have hp (z : ℂ) : P.eval z = (U.eval z)^n-1+D.eval (U.eval z) := by simp [P]
  have hd (z : ℂ) (hz : ‖z‖ = 1) : ‖P.eval z - (1/4:ℂ)*z‖ < ‖(1/4:ℂ)‖ := by
    have he : ‖1+(radius n:ℂ)*z-1‖ = radius n := by
      rw [add_sub_cancel_left,norm_mul,hz,mul_one,Complex.norm_real,
          Real.norm_eq_abs,abs_of_pos hr]
    have ht := short_remainder 1 (1+(radius n:ℂ)*z) (by simp) (i:=n)
      (by rw [he,hnr]; norm_num)
    have hnr' : (n:ℂ)*(radius n:ℂ) = 1/4 := by
      simpa only [Complex.ofReal_mul, Complex.ofReal_natCast,Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat] using congrArg Complex.ofReal hnr
    rw [he,← mul_pow,hnr,one_pow,one_pow,mul_one,add_sub_cancel_left,
      ← mul_assoc,hnr'] at ht
    rw [hp,e,mul_pow,← pow_mul,mul_comm t n,pow_mul,hω.pow_eq_one,one_pow,one_mul,
        add_sub_right_comm]
    have hb := (boundary D hD ω t z hz).trans_lt h
    exact (norm_add_le ..).trans_lt (by norm_num; linarith)
  obtain ⟨x,hx,hp₁,_⟩ := linear_disk hd
  refine ⟨U.eval x,?_,by rwa [← hp]⟩
  rw [e,show ω^t*(1+(radius n:ℂ)*x)-ω^t = ω^t*((radius n:ℂ)*x) by ring,
      norm_mul,norm_pow,hω.norm'_eq_one hn.ne',one_pow,one_mul,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  exact mul_lt_of_lt_one_right hr hx

/-- At most 12 ε n angles can fail to have a representative in
their radius-1/(4n) disk. This uses no forward-error hypothesis. -/
theorem missing (hn : 0 < n) (hω : IsPrimitiveRoot ω n)
    (D : ℂ[X]) (hD : D.natDegree < n) {ε : ℝ} (he : 0 ≤ ε)
    (herr : (∑ k ∈ range n, ‖D.coeff k‖^2) ≤ 2*ε^2) :
    ∃ bad : Finset ℕ, (bad.card:ℝ) ≤ 12*n*ε ∧
      ∀ t < n, t ∉ bad → ∃ z : ℂ, ‖z-ω^t‖ < radius n ∧ z^n-1+D.eval z = 0 := by
  let bad := (range n).filter fun t => 1/6 ≤ mass D n ω t
  have hb : (bad.card:ℝ)*(1/6) ≤ 2*n*ε := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (s:=bad) (fun t ht => (mem_filter.mp ht).2)).trans
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun i _ _ => sum_nonneg fun j _ => norm_nonneg _)).trans (total hn hω D he herr))
  exact ⟨bad,by linarith,fun t ht ht' => near hn hω D hD t
    (lt_of_not_ge (fun h => ht' (mem_filter.mpr ⟨mem_range.mpr ht,h⟩)))⟩

end
end CertifiedRoots.DyadicRecovery.Spread
