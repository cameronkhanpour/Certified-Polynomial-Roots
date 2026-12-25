import CertifiedRoots.AllRoots.TerminalTest

/-! Counting on the computed tree. The last level is a full refresh.
Its rounded coefficients are the ones used by the linear test. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Grid
open Polynomial Finset DyadicRecovery DyadicRecovery.Trace DyadicRecovery.Plan DyadicRecovery.Screen Traversal
open scoped Classical
variable {a : Input} {g : ℕ} {f : Frame} {P : ℂ[X]} (M : Model a g f P)

theorem model_chart : Chart a g (model M.v (a.degree g)) := by
  refine ⟨Graeffe.model_degree ..,?_⟩
  unfold DyadicRecovery.mass
  simp only [one_pow,mul_one]
  refine le_trans ?_ M.mass
  refine le_trans ?_ (le_mul_of_one_le_right (sum_nonneg (fun _ _ => norm_nonneg _))
    (one_le_pow₀ (one_le_pow₀ (by norm_num))))
  exact (sum_congr rfl (fun j hj => congrArg norm (Graeffe.model_coeff _ hj))).le

def countTree : Tree a g false (model M.v (a.degree g)) :=
  ⟨model_chart M,depth a g,le_trans (le_max_left ..) (le_max_right ..),fun _ _ => True⟩

def last (j : Key) :=
  values (fullBits a g) ((countTree M).row (depth a g) j).poly.coeff

def lastError (j : Key) := side (fullBits a g)*((countTree M).row (depth a g) j).err

lemma last_close {j : Key} (hj : j ∈ cells (countTree M).branch (depth a g)) :
    DyadicRecovery.weight (fun i => last M j i - jet M.v (a.degree g)
      (center (depth a g) j) (rad a g) i) (a.degree g) ≤ lastError M j := by
  let t := countTree M
  let W := localPoly (model M.v (a.degree g)) (depth a g) j
  have h := (t.final_full hj).valid 0 0
  have data : DyadicRecovery.weight (fun i => last M j i-W.coeff i) (a.degree g) ≤ lastError M j :=
    unscale_close (p:=W) (sel:=false) (B:=fullBits a g) h
  refine le_trans ?_ data
  apply le_of_eq
  unfold DyadicRecovery.weight
  refine sum_congr rfl fun i hi => ?_
  have eq : W = model (jet M.v (a.degree g) (center (depth a g) j) (rad a g)) (a.degree g) := by
    rw [model_jet]
    simp only [W,localPoly,shifted,depth_eq]
  dsimp only
  rw [eq,Graeffe.model_coeff _ hi]

def tips : Finset Key :=
  (cells (countTree M).branch (depth a g)).filter fun j =>
    ‖center (depth a g) j‖ + rad a g ≤ f.R ∧
      (countTree M).high (depth a g) j ∧
      ((countTree M).row (depth a g) j).linear (threshold a g)

private lemma linear_root {d : ℕ} {w : ℂ[X]} {e : ℝ} {v : ℕ → ℂ} (hd : 1 ≤ d)
    (test : linear v d e)
    (close : ∀ z, ‖z‖ = 1 → ‖w.eval z-∑ i ∈ range (d+1), v i*z^i‖ ≤ e) :
    ∃ z, ‖z‖ < 1 ∧ w.eval z = 0 := by
  obtain ⟨z,hz,root,_⟩ := computed_disk v (Nat.succ_lt_succ hd) close test
  exact ⟨z,hz,root⟩

lemma gate {j : Key} (hj : j ∈ cells (countTree M).branch (depth a g)) :
    ((countTree M).row (depth a g) j).linear (threshold a g) ↔
      linear (last M j) (a.degree g) (err a g + lastError M j) := by
  let t := countTree M
  have full := t.final_full hj
  have hm : 1 ≤ (t.row t.stop j).deg := by
    rw [full.shape]
    have := length_min t.limit
    omega
  exact linear_equiv full.stored hm (full.valid 0 0).cap

lemma gate_high {j : Key} (hj : j ∈ cells (countTree M).branch (depth a g))
    (h : ((countTree M).row (depth a g) j).linear (threshold a g)) :
    (countTree M).high (depth a g) j := by
  let t := countTree M
  change (t.row t.stop j).linear (threshold a g) at h
  rw [Tree.row,ite_eq_right (lt_irrefl _)] at h
  exact linear_high (t.valid le_rfl hj) h

attribute [local irreducible] last lastError

theorem witness {j : Key} (hj : j ∈ tips M) :
    ∃ z, ‖z-center (depth a g) j‖ ≤ rad a g ∧ (f.localize P).eval z = 0 := by
  let w := center (depth a g) j
  let h := rad a g
  let W := shifted (model M.v (a.degree g)) w h
  have hh : 0 < h := side_pos _
  simp only [Grid.tips,mem_filter] at hj
  obtain ⟨cell,fit,_,passes⟩ := hj
  have test := (gate M cell).mp passes
  have H (z : ℂ) (hz : ‖z‖ = 1) :
      ‖(shifted (f.localize P) w h).eval z -
        ∑ k ∈ range (a.degree g+1), last M j k*z^k‖ ≤ err a g + lastError M j := by
    rw [←eval_model]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (W.eval z) _).trans (add_le_add ?_ ?_)
    · unfold W
      rw [shifted,shifted,eval_comp,eval_comp,eval_add,eval_C,eval_mul,eval_C,eval_X]
      apply M.close
      refine (norm_add_le ..).trans ?_
      rw [norm_mul,hz,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
      exact fit
    · rw [norm_sub_rev]
      have deg : W.natDegree ≤ a.degree g := shifted_degree (Graeffe.model_degree ..) ..
      refine (eval_discrepancy _ _ deg hz.le).trans ?_
      refine le_trans ?_ (last_close M cell)
      unfold DyadicRecovery.weight
      apply sum_le_sum
      intro i hi
      dsimp only
      rw [show W = model (jet M.v (a.degree g) w h) (a.degree g) from (model_jet ..).symm,
        Graeffe.model_coeff _ hi]

  obtain ⟨z,hz,hroot⟩ := linear_root (d:=a.degree g) (v:=last M j) (e:=err a g + lastError M j)
    (w:=shifted (f.localize P) w h) (a.degree_bound g).1 test H
  rw [shifted,eval_comp,eval_add,eval_C,eval_mul,eval_C,eval_X] at hroot
  refine ⟨_,?_,hroot⟩
  change ‖w+↑h*z-w‖ ≤ h
  rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
  exact mul_le_of_le_one_right hh.le hz.le

lemma empty_cell {k : ℕ} {j : Key} (hk : k < depth a g)
    (hj : j ∈ cells (countTree M).branch k) (big : (countTree M).high k j)
    (test : (countTree M).clear k j) :
    ∀ x : ℂ, ‖x-center k j‖ < 128*side k/2 → (model M.v (a.degree g)).eval x ≠ 0 := by
  intro x hx hz
  have pos := mul_pos (by norm_num : (0:ℝ) < 128) (side_pos k)
  let R := 128*side k
  let z := (x-center k j)/(R:ℂ)
  have small : ‖z‖ < 1 := by
    unfold z
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,div_lt_iff₀ pos]
    linarith
  apply (not_le.mpr small)
  apply (countTree M).inner hk hj big test
  simp only [view,Bool.false_eq_true,ite_false,localPoly,shifted,eval_comp,eval_add,
    eval_C,eval_mul,eval_X]
  unfold z R
  rwa [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr pos.ne'),add_sub_cancel]

set_option maxHeartbeats 600000 in
theorem trace (emitted : Set ℂ)
    (seen : ∀ j ∈ tips M, ∃ z ∈ emitted, ‖z-center (depth a g) j‖ ≤ rad a g ∧
      (f.localize P).eval z = 0) :
    Count (region a f) emitted (f.localize P) M.v (a.degree g) (rad a g) (err a g) 0 1 128 := by
  let t := countTree M
  suffices ∀ left k : ℕ, k + left = depth a g → ∀ j ∈ cells t.branch k,
      Count (region a f) emitted (f.localize P) M.v (a.degree g) (rad a g) (err a g)
        (center k j) (side k) (128*side k) by
    simpa [side] using this _ 0 (Nat.zero_add _) (0,0) (by simp [cells])
  intro left
  induction left with
  | zero =>
    intro k hk j hj
    have eq : k = depth a g := by omega
    subst k
    rw [depth_eq]
    have low : lastError M j ≤ err a g := by
      unfold lastError
      exact terminal_error t hj
    refine .terminal (last M j) ((last_close M hj).trans low) ?_
    rintro ⟨x,hx,inc⟩ test
    apply seen j
    simp only [Grid.tips,mem_filter]

    have hit := (gate M hj).mpr (linear_of_dominates test low)
    refine ⟨hj,?_,gate_high M hj hit,hit⟩
    have m := Trace.close inc (s:=4*side (depth a g)) le_rfl
    have r := norm_sub_norm_le (center (depth a g) j) x
    rw [norm_sub_rev] at r
    linarith [depth_eq a g,terminal_margin a g,hx.2,side_pos (depth a g)]
  | succ l ih =>
    intro k hk j hj
    have small : k < t.stop := by change k < depth a g; omega
    by_cases big : t.high k j
    · by_cases hc : t.clear k j
      · exact .empty (empty_cell M small hj big hc)
      have hb : t.branch k j := ⟨t.reached k ▸ hj,small,big,trivial,hc⟩
      have h : side (depth a g) ≤ side (k+1) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      rw [side_next] at h
      apply Count.branch (by linarith [depth_eq a g])
      intro x y
      rw [←next_center,←side_next,show 128*side k/2 = 128*side (k+1) by rw [side_next]; ring]
      exact ih _ (by omega) _ (descend hj hb x y)
    apply Count.small
    have low := t.tiny small.le hj big
    change Shift.circle (a.degree g) 1 (localPoly (model M.v (a.degree g)) k j).coeff ≤
      2*err a g at low
    rw [localPoly,shifted,←model_jet,←side_unit] at low
    refine le_trans ?_ (low.trans (by linarith [show 0 < err a g from side_pos _]))
    unfold DyadicRecovery.weight
    apply sum_le_sum
    intro i hi
    rw [Graeffe.model_coeff _ hi]
    exact Complex.norm_le_abs_re_add_abs_im _

end CertifiedRoots.AllRoots.Grid
