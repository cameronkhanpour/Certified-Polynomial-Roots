import CertifiedRoots.AllRoots.Journals
import CertifiedRoots.AllRoots.Angular
import CertifiedRoots.DyadicRecovery.Convert

/-! One identity chart or a ring chart, with the chart coefficients
floored to the final fixed grid. Ring charts use the rounded radial
recurrence, bucket floors and grouped angular transform. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Traversal
open Polynomial Finset DyadicRecovery DyadicRecovery.Conversion DyadicRecovery.Plan

structure Frame where
  c : ℂ
  σ : ℂ
  R : ℝ
  compute : Input → ℕ → (ℕ → ℂ) → ℕ → ℂ

def Frame.localize (f : Frame) (P : ℂ[X]) := P.comp (C f.c + C f.σ*X)

structure Model (a : Input) (g : ℕ) (f : Frame) (P : ℂ[X]) where
  v : ℕ → ℂ
  rounded : ∀ j, ∃ z, v j = down (side (a.G g+a.n.size+18)) z
  mass : (∑ j ∈ range (a.degree g+1), ‖v j‖) * ((2:ℝ)^a.n.size)^2 ≤ 2^a.C g
  close : ∀ z : ℂ, ‖z‖ ≤ f.R →
    ‖(f.localize P).eval z - (model v (a.degree g)).eval z‖ ≤ side (a.G g)

def quantize (a : Input) (g : ℕ) (x : ℕ → ℂ) (j : ℕ) := down (side (a.G g+a.n.size+18)) (x j)

def Fits (a : Input) (g : ℕ) (f : Frame) :=
  ‖f.σ‖ ≤ 1 ∧ ∀ w : ℕ → ℂ, (∀ i ≤ a.n, ‖w i‖ ≤ 2^a.τ) →
    ∃ M : Model a g f (model w a.n), M.v = quantize a g (f.compute a g w)

variable {a : Input} {g : ℕ}

lemma row_mass {w : ℕ → ℂ} (hw : ∀ i ≤ a.n, ‖w i‖ ≤ 2^a.τ) :
    ∑ i ∈ range (a.n+1), ‖w i‖ ≤ (2:ℝ)^(a.τ+a.n.size) := by
  have hn : (a.n:ℝ)+1 ≤ 2^a.n.size := by exact_mod_cast Nat.lt_size_self _
  refine (sum_le_card_nsmul _ _ _ (fun i hi => hw i (Nat.le_of_lt_succ (mem_range.mp hi)))).trans ?_
  rw [card_range,nsmul_eq_mul,pow_add,mul_comm]
  push_cast
  gcongr

private theorem rounding (a : Input) (g : ℕ) (x : ℕ → ℂ) (j : ℕ) :
    ‖x j - quantize a g x j‖ ≤ 4/2^(a.G g+a.n.size+18) := by
  rw [norm_sub_rev]
  refine (floor_error (side_pos _) (x j)).trans ?_
  unfold side
  rw [← mul_div_assoc,mul_one]
  gcongr
  norm_num

private theorem rounded_mass (x y : ℕ → ℂ) {s : ℕ}
    (err : ∀ j, ‖x j - quantize a g y j‖ ≤ 4/2^(a.G g+a.n.size+18))
    (hs : a.τ + a.n.size + s + 2*a.n.size + 1 ≤ a.C g)
    (hx : ∑ j ∈ range (a.degree g+1), ‖x j‖ ≤ (2:ℝ)^s * 2^(a.τ+a.n.size)) :
    (∑ j ∈ range (a.degree g+1), ‖quantize a g y j‖) * ((2:ℝ)^a.n.size)^2 ≤ 2^a.C g := by
  have hd : a.degree g + 1 ≤ 2^a.n.size :=
    Nat.succ_le_of_lt ((a.degree_bound g).2.trans_lt (Nat.lt_size_self _))
  have hδ : (∑ _ ∈ range (a.degree g+1), 4/(2:ℝ)^(a.G g+a.n.size+18)) ≤ 1 := by
    rw [sum_const,card_range,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (Nat.mul_le_mul_right 4 hd).trans
      (show 2^a.n.size*4 ≤ 2^(a.G g+a.n.size+18) by
        rw [show 4 = 2^2 by rfl,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega))
  have h : (∑ j ∈ range (a.degree g+1), ‖quantize a g y j‖) ≤
       2^s * (2:ℝ)^(a.τ+a.n.size) + 1 := by
    refine le_trans ?_ (add_le_add hx hδ)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have e := norm_sub_norm_le (quantize a g y j) (x j)
    rw [norm_sub_rev] at e
    linarith [err j]
  rw [← pow_add] at h
  have hh : 1 ≤ (2:ℝ)^(s+(a.τ+a.n.size)) := one_le_pow₀ (by norm_num)
  calc
    _ ≤ (2:ℝ)^(s+(a.τ+a.n.size)+1) * ((2:ℝ)^a.n.size)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [pow_succ]; linarith
    _ ≤ _ := by rw [← pow_mul,← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)

def identityFrame (a : Input) : Frame := ⟨0,1,1+side (a.n.size+1),fun _ _ w => w⟩

theorem identity_fits (hd : a.degree g = a.n) : Fits a g (identityFrame a) := by
  refine ⟨by simp [identityFrame],?_⟩
  intro w hw
  refine ⟨⟨quantize a g w,fun j => ⟨_,rfl⟩,rounded_mass (s:=0) w w (rounding a g w) ?_ ?_,?_⟩,rfl⟩
  · unfold Input.C; split <;> omega
  · simpa [hd] using row_mass hw
  intro z hz
  have grow (j : ℕ) (hj : j ≤ a.n) : ‖z‖^j ≤ 4 := by
    have le : (j:ℝ) ≤ 2^(a.n.size+1) := by
      exact_mod_cast hj.trans ((Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    refine (pow_le_pow_left₀ (norm_nonneg _) hz _).trans ?_
    change (1+side (a.n.size+1))^j ≤ 4
    have t : (j:ℝ)*side (a.n.size+1) ≤ (1:ℕ) := by
      unfold side
      rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
      simpa using le
    convert Ring.expanded (side (a.n.size+1)) (s:=1) (by linarith [side_pos (a.n.size+1)]) t using 1
    norm_num
  simp only [Frame.localize,identityFrame,eval_comp,eval_add,eval_C,eval_mul,eval_X,one_mul,
    zero_add,hd,eval_model,← sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ range (a.n+1), 4/2^(a.G g+a.n.size+18)*(4:ℝ) := by
      apply sum_le_sum
      intro j hj
      rw [← sub_mul,norm_mul,norm_pow]
      exact mul_le_mul (rounding ..) (grow _ (Nat.le_of_lt_succ (mem_range.mp hj)))
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      have hn : ((a.n+1:ℕ):ℝ) ≤ 2^a.n.size := by exact_mod_cast Nat.lt_size_self _
      refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_
      unfold side
      rw [pow_add,pow_add]
      field_simp
      norm_num

def angular (a : Input) (g σ t : ℕ) (r : ℝ) (ω : ℂ) (w : ℕ → ℂ) :=
  Transform.row t (min (t-2) (a.L.size/2-1)) (a.G g+a.n.size+18) a.n.size a.τ
    (growth a σ r) (limit a g σ r) w r (1/σ) ω

def polar (σ t : ℕ) (r : ℝ) (ω : ℂ) : Frame := ⟨ω*r,ω*(↑(1/(σ:ℝ)):ℂ),2/3,
  fun a g w =>
    let K := limit a g σ r
    zeroHigh (orders a g K σ (growth a σ r)) (angular a g σ t r ω w)⟩

set_option maxHeartbeats 700000 in
theorem polar_fits (hv : a.Valid g) (hd : a.degree g ≠ a.n)
    {σ : ℕ} (hs : 2 ≤ σ) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1)
    {t : ℕ} (ht : t ≤ a.n.size+4) {ω : ℂ} (hω : ω^(2^t:ℕ) = 1)
    (reg : r+3/(2*σ) ≤ 1 ∨ (r+1/(2*σ) ≤ 1 ∧ a.n ≤ σ*a.span)) :
    Fits a g (polar σ t r ω) := by
  have hw := Complex.norm_eq_one_of_pow_eq_one hω (by positivity)
  have sp : 0 < (σ:ℝ) := by positivity
  refine ⟨?_,?_⟩
  · simp [polar,hw,inv_le_one_of_one_le₀
      (show (1:ℝ) ≤ σ by exact_mod_cast (by omega : 1 ≤ σ))]
  intro w hw'
  let v := fun i => w i * ω^i
  let K := limit a g σ r
  let S := growth a σ r
  let d := orders a g K σ S
  let x := jet v K r (1/σ)
  have hs' : 0 < σ := by omega
  have hk : K ≤ a.n := limit_le ..
  have hg : S ≤ a.span := growth_le hs' (reg.imp_right And.right)
  obtain ⟨dd,dk⟩ : d ≤ a.degree g ∧ d ≤ K := order_bound ..
  have hrow : ∑ i ∈ range (a.n+1), ‖v i‖ ≤ (2:ℝ)^(a.τ+a.n.size) := by
    simpa [v,norm_mul,norm_pow,hw] using row_mass hw'
  have grow (i) (hi : i ≤ K) :
      (1/(σ:ℝ)*(3/2) + ‖(r:ℂ)‖)^i ≤ 2^(2*S) ∧
      (1/(σ:ℝ)*1 + ‖(r:ℂ)‖)^i ≤ 2^(2*((a.span+1)/2)) := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
    have hlo : 0 ≤ 1/(σ:ℝ) := by positivity
    by_cases h : r+3/(2*(σ:ℝ)) ≤ 1
    · rw [show (3:ℝ)/(2*σ) = 1/σ*(3/2) by ring] at h
      exact ⟨(pow_le_one₀ (by positivity) (by linarith)).trans (one_le_pow₀ (by norm_num)),
        (pow_le_one₀ (by positivity) (by linarith)).trans (one_le_pow₀ (by norm_num))⟩
    have hn : a.n ≤ σ*S := growth_ge hs' h
    have hq : (i:ℝ)/σ ≤ S := (div_le_iff₀ sp).mpr (by
      exact_mod_cast hi.trans (hk.trans (hn.trans_eq (Nat.mul_comm ..))))
    have hg' : (S:ℝ) ≤ a.span := by exact_mod_cast hg
    have h := (reg.resolve_left h).1
    have ha : (a.span:ℝ) ≤ 2*((a.span+1)/2:ℕ) := by exact_mod_cast (by omega : a.span ≤ 2*((a.span+1)/2))
    rw [show (1:ℝ)/(2*σ) = (1/σ)/2 by ring] at h
    constructor
    · refine (pow_le_pow_left₀ (by positivity) (by linarith : 1/(σ:ℝ)*(3/2)+r ≤ 1+1/σ) _).trans
        (Ring.expanded _ (by positivity) ?_)
      rwa [← mul_div_assoc,mul_one]
    · refine (pow_le_pow_left₀ (by positivity) (by linarith : 1/(σ:ℝ)*1+r ≤ 1+(1/σ)/2) _).trans
        (Ring.expanded _ (by positivity) ?_)
      rw [← mul_div_assoc,← mul_div_assoc,mul_one]
      linarith
  let y := angular a g σ t r ω w
  have radial : (r+1/(σ:ℝ))^K ≤ 2^S := by
    apply Transform.growth hr (by positivity)
    by_cases h : r+3/(2*(σ:ℝ)) ≤ 1
    · have e : r+1/(σ:ℝ)-1 ≤ 0 := by
        rw [show (3:ℝ)/(2*σ) = 1/σ*(3/2) by ring] at h
        linarith [show (0:ℝ) ≤ 1/σ by positivity]
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) e).trans (by positivity)
    have hn : a.n ≤ σ*S := growth_ge hs' h
    have hq : (K:ℝ)/σ ≤ S := (div_le_iff₀ sp).mpr (by
      exact_mod_cast hk.trans (hn.trans_eq (Nat.mul_comm ..)))
    have h1 := (reg.resolve_left h).1
    rw [show (1:ℝ)/(2*σ) = (1/σ)/2 by ring] at h1
    rw [div_eq_mul_one_div] at hq
    linarith [mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ K by positivity)]
  have round (j : ℕ) : ‖x j - quantize a g y j‖ ≤ 4/2^(a.G g+a.n.size+18) := by
    rw [norm_sub_rev]
    apply Angles.final_floor (x:=y j)
    · exact Transform.correct hr (by positivity) radial (hk.trans_lt (Nat.lt_size_self _))
        ht hω (fun i hi => hw' i (hi.trans hk)) (min (t-2) (a.L.size/2-1))
        (a.G g+a.n.size+18) j
    · simpa only [quantize,side,←mul_div_assoc,mul_one] using
        floor_error (side_pos (a.G g+a.n.size+18)) (y j)
  have pad (j : ℕ) :
      ‖zeroHigh d x j - quantize a g (zeroHigh d y) j‖ ≤ 4/2^(a.G g+a.n.size+18) := by
    by_cases hj : j ≤ d
    · simpa only [zeroHigh,hj,ite_true,quantize] using round j
    · simpa only [zeroHigh,ite_eq_right hj,quantize] using rounding a g (fun _ => 0) j
  refine ⟨⟨quantize a g (zeroHigh d y),fun j => ⟨_,rfl⟩,
    rounded_mass (s:=2*((a.span+1)/2)) (zeroHigh d x) (zeroHigh d y) pad ?_ ?_,?_⟩,rfl⟩
  · unfold Input.C; split <;> omega
  · have h := Ring.weighted_bound v (r:ℂ) (h:=1/σ) (R:=1) (by positivity) (by norm_num)
      hk hrow (fun i hi => (grow i hi).2)
    simp only [one_pow,mul_one] at h
    rw [← sum_subset (range_mono (Nat.succ_le_succ dd))]
    · refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ dk))
        (fun _ _ _ => norm_nonneg _)).trans h)
      exact (sum_congr rfl fun i hi => by simp [zeroHigh,x,Nat.le_of_lt_succ (mem_range.mp hi)]).le
    intro j _ hj
    rw [mem_range] at hj
    simp [zeroHigh,show ¬j ≤ d by omega]
  intro z hz
  have eq : ((polar σ t r ω).localize (model w a.n)).eval z =
      (model v a.n).eval (r + ((1/(σ:ℝ):ℝ):ℂ)*z) := by
    rw [Frame.localize,eval_comp,eval_add,eval_mul,eval_C,eval_C,eval_X,eval_model,eval_model]
    refine sum_congr rfl fun i _ => ?_
    simp only [polar,v,mul_assoc,← mul_add,mul_pow]
  have truncate : quantize a g (zeroHigh d y) = zeroHigh d (quantize a g y) := by
    funext j
    by_cases hj : j ≤ d
    · simp [zeroHigh,hj,quantize]
    · apply Complex.ext <;> simp [zeroHigh,hj,quantize,down]
  rw [eq,truncate,model_zeroHigh dd]
  exact Ring.uniform (s:=S) v _ _ hk dk (Nat.lt_size_self _) hs'
    (by simpa [Complex.norm_real,abs_of_nonneg hr]) hrow
    (limit_spec a g σ hr) (fun i hi => (grow i hi).1)
    (order_safe hv hd hg K σ) (fun j _ => round j) z hz

end CertifiedRoots.AllRoots.Traversal
