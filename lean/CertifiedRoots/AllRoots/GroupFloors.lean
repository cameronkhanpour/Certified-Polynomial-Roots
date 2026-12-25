import CertifiedRoots.AllRoots.Bluestein

/-! Four componentwise floors per chirp block. The error of the
rounded input products is summed before rounding the convolution
coefficient and multiplying by the final chirp. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Chirp
open Finset Polynomial DyadicRecovery.Conversion
open scoped ComplexConjugate
variable {v δ : ℝ} {f a : ℕ}

def prepare (v : ℝ) (f a l : ℕ) (x : ℕ → ℂ) (j : ℕ) :=
  down v (down v (x j * Twiddle.power v (f+a) (l*j)) * table v f j)

def rounded (v : ℝ) (f a : ℕ) (x : ℕ → ℂ) (ω : ℂ) :=
  let k := index (f+a) ω
  let i := k/2^a
  let p := convolve v f (prepare v f a (k%2^a) x)
  down v (down v (p.coeff (2^f-1+i)) * table v f i)

private lemma round_mul {x y z : ℂ} {e : ℝ} (hv : 0 < v)
    (he : ‖x-y‖ ≤ e) (hz : ‖z‖ ≤ 17/16) :
    ‖down v (x*z)-y*z‖ ≤ 2*v+e*(17/16) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (x*z) _).trans
    (add_le_add (floor_error hv _) ?_)
  rw [←sub_mul,norm_mul]
  exact mul_le_mul he hz (norm_nonneg _) ((norm_nonneg _).trans he)

lemma rounding (hv : 0 < v) (ht : v ≤ 1/1024) (hu : δ ≤ 1/16)
    (hd : 64*((f+a:ℕ)+1:ℝ)*v ≤ δ) (x : ℕ → ℂ) {ω : ℂ}
    (hr : ω^(2^(f+a):ℕ) = 1) :
    ‖rounded v f a x ω-group v f a x ω‖ ≤ 10*(2:ℝ)^f*v := by
  let k := index (f+a) ω
  let l := k%2^a
  let i := k/2^a
  have hi : i < 2^f := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (by rw [←pow_add]; exact (index_spec hr).1)
  have norm (j : ℕ) : ‖table v f j‖ ≤ 17/16 := by
    have h : 64*((f+1:ℕ):ℝ)*v ≤ δ := by
      refine le_trans ?_ hd
      gcongr
      exact_mod_cast (show f+1 ≤ f+a+1 by omega)
    have e := Twiddle.power_error hv ht (f+1) (j*j) (h.trans (by linarith))
    have t := norm_sub_norm_le (Twiddle.power v (f+1) (j*j)) (Twiddle.unit (f+1)^(j*j))
    rw [norm_unit] at t
    unfold table
    linarith
  let y := prepare v f a l x
  let z := fun j => x j * first v f a l j
  have base (j : ℕ) : ‖y j-z j‖ ≤ 2*v+(2*v)*(17/16) := by
    unfold y z prepare first
    rw [←mul_assoc (x j) (Twiddle.power ..)]
    exact round_mul hv (floor_error hv _) (norm j)
  let Y := (convolve v f y).coeff (2^f-1+i)
  let Z := (convolve v f z).coeff (2^f-1+i)
  have e : ‖Y-Z‖ ≤ (2:ℝ)^f*((2*v+2*v*(17/16))*(17/16)) := by
    unfold Y Z
    rw [read _ _ _ _ hi,read _ _ _ _ hi,←sum_sub_distrib]
    refine (norm_sum_le ..).trans ?_
    refine (sum_le_card_nsmul _ _ ((2*v+2*v*(17/16))*(17/16)) ?_).trans_eq
      (by rw [nsmul_eq_mul,card_range,Nat.cast_pow,Nat.cast_ofNat])
    intro j _
    rw [←sub_mul,norm_mul,Complex.norm_conj]
    exact mul_le_mul (base j) (norm _) (norm_nonneg _) (by positivity)
  have e' := (norm_sub_le_norm_sub_add_norm_sub _ Y Z).trans (add_le_add (floor_error hv _) e)
  refine (round_mul hv e' (norm i)).trans ?_
  linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=f) (by norm_num : (1:ℝ) ≤ 2)) hv.le]

end CertifiedRoots.AllRoots.Chirp
