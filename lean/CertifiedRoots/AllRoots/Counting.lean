import CertifiedRoots.AllRoots.Atlas

/-! Count traversal at the selected pair. Exact translations suffice
for this realization. Screened cells stop with a certificate and the
retained terminal centers are a finite set defined from coefficients. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Traversal
open Finset Polynomial DyadicRecovery DyadicRecovery.Trace DyadicRecovery.Screen DyadicRecovery.Plan
open scoped Classical

variable {a : Input} {g : ℕ} {P : ℂ[X]} {f : Frame}

def region (a : Input) (f : Frame) := {x : ℂ | ‖x‖ ≤ 1 ∧ ‖x‖ + side (a.n.size+6) ≤ f.R}

def splitValue (M : Model a g f P) : Branch := fun k j =>
  let p := localPoly (model M.v (a.degree g)) k j
  side (a.G g) < weight p.coeff (a.degree g) ∧ ¬clear p (a.degree g)

theorem value_splits (M : Model a g f P) :
    Splits (splitValue M) (model M.v (a.degree g)) := by
  let V := model M.v (a.degree g)
  have hp : V.natDegree ≤ a.degree g := Graeffe.model_degree ..
  intro k j h
  constructor
  · intro zero
    change V = 0 at zero
    have ht : side (a.G g) < weight (localPoly V k j).coeff (a.degree g) := h.1
    simp [localPoly,shifted,zero,weight,components] at ht
    linarith [side_pos (a.G g)]
  obtain ⟨z,hz,lt⟩ := not_forall.mp (mt (clear_outer (a.degree_bound g).1
    (shifted_degree hp (center k j) (128*side k))) h.2) |>.imp (fun _ x => not_imp.mp x)
  rw [shifted,eval_comp,eval_add,eval_C,eval_mul,eval_C,eval_X] at hz
  refine ⟨_,hz,?_⟩
  rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (mul_pos (by norm_num) (side_pos _))]
  nlinarith [lt_of_not_ge lt,side_pos k]

theorem value_level (M : Model a g f P) (k : ℕ) :
    Packing.Level (a.degree g) ((cells (splitValue M) k).filter (splitValue M k)) :=
  level_of_near (Graeffe.model_degree ..) _ k (value_splits M k)

def depth (a : Input) (g : ℕ) := a.m g + 7
def rad (a : Input) (g : ℕ) := side (a.m g)
def err (a : Input) (g : ℕ) := side (a.G g)

def tips (M : Model a g f P) : Finset Key :=
  (cells (splitValue M) (depth a g)).filter fun j =>
    let w := center (depth a g) j
    ‖w‖ + rad a g ≤ f.R ∧
      Dominates (jet M.v (a.degree g) w (rad a g)) (a.degree g) (err a g)

lemma depth_eq (a : Input) (g : ℕ) : 128*side (depth a g) = rad a g := by
  unfold depth rad side
  rw [pow_add]
  field_simp
  norm_num

lemma terminal_margin (a : Input) (g : ℕ) :
    2*rad a g ≤ side (a.n.size+6) := by
  have hm : a.n.size + 6 + 1 ≤ a.m g := by unfold Input.m; omega
  have h : side (a.m g) ≤ side (a.n.size+6+1) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  rw [side_next] at h
  unfold rad; linarith

lemma terminal_witness (M : Model a g f P) {j : Key} (hj : j ∈ tips M) :
    ∃ z, ‖z-center (depth a g) j‖ ≤ rad a g ∧ (f.localize P).eval z = 0 := by
  let w := center (depth a g) j
  let h := rad a g
  let v := jet M.v (a.degree g) w h
  have hh : 0 < h := side_pos _
  have he : 0 < err a g := side_pos _
  obtain ⟨fit,test⟩ := (mem_filter.mp hj).2
  have H (z : ℂ) (hz : ‖z‖ = 1) :
      ‖(shifted (f.localize P) w h).eval z -
        ∑ k ∈ range (a.degree g+1), v k*z^k‖ ≤ err a g := by
    rw [← eval_model]
    unfold v
    rw [model_jet,shifted,eval_comp,eval_comp,eval_add,eval_C,eval_mul,eval_C,eval_X]
    apply M.close
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,hz,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
    exact fit
  have ht : (∑ k ∈ (range (a.degree g+1)).erase 1, components (v k)) + err a g <
      max |(v 1).re| |(v 1).im| :=
    (lt_add_of_pos_right _ he).trans test
  obtain ⟨z,hz,hroot,_⟩ := computed_disk v (Nat.succ_lt_succ (a.degree_bound g).1) H ht
  rw [shifted,eval_comp,eval_add,eval_C,eval_mul,eval_C,eval_X] at hroot
  refine ⟨_,?_,hroot⟩
  change ‖w+↑h*z-w‖ ≤ h
  rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
  exact mul_le_of_le_one_right hh.le hz.le

lemma screen_empty {v : ℕ → ℂ} {d : ℕ} {k : ℕ} {j : Key}
    (h : clear (localPoly (model v d) k j) d) :
    ∀ x : ℂ, ‖x-center k j‖ < 128*side k/2 → (model v d).eval x ≠ 0 := by
  intro x hx hz
  have pos := mul_pos (by norm_num : (0:ℝ) < 128) (side_pos k)
  let w := center k j
  let R := 128*side k
  let z := (x-w)/(R:ℂ)
  have small : ‖z‖ < 1 := by
    unfold z
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,div_lt_iff₀ pos]
    unfold w; linarith
  apply (not_le.mpr small)
  apply clear_inner (shifted_degree (Graeffe.model_degree v d) w R) h
  rw [shifted,eval_comp,eval_add,eval_C,eval_mul,eval_C,eval_X]
  unfold z
  rwa [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr pos.ne'),add_sub_cancel]

set_option maxHeartbeats 600000 in
theorem count_trace (M : Model a g f P) (emitted : Set ℂ)
    (seen : ∀ j ∈ tips M, ∃ z ∈ emitted, ‖z-center (depth a g) j‖ ≤ rad a g ∧
      (f.localize P).eval z = 0) :
    Count (region a f) emitted (f.localize P) M.v (a.degree g) (rad a g) (err a g) 0 1 128 := by
  suffices ∀ left k : ℕ, k + left = depth a g → ∀ j ∈ cells (splitValue M) k,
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
    refine .terminal (jet M.v (a.degree g) (center (depth a g) j) (rad a g)) (by simp [components]; exact (side_pos _).le) ?_
    rintro ⟨x,hx,inc⟩ test
    apply seen j
    refine mem_filter.mpr ⟨hj,?_,test⟩
    have m := close inc (s:=4*side (depth a g)) le_rfl
    have r := norm_sub_norm_le (center (depth a g) j) x
    rw [norm_sub_rev] at r
    linarith [depth_eq a g,terminal_margin a g,hx.2,side_pos (depth a g)]
  | succ l ih =>
    intro k hk j hj
    let W := localPoly (model M.v (a.degree g)) k j
    by_cases low : weight W.coeff (a.degree g) ≤ err a g
    · apply Count.small
      have eq : W = model (jet M.v (a.degree g) (center k j) (128 * side k)) (a.degree g) :=
        (model_jet ..).symm
      rw [eq,weight] at low
      refine le_trans ?_ (low.trans (le_mul_of_one_le_left (side_pos _).le (by norm_num)))
      apply sum_le_sum
      intro i hi
      rw [Graeffe.model_coeff _ hi]
      exact Complex.norm_le_abs_re_add_abs_im _
    by_cases hc : clear W (a.degree g)
    · exact .empty (screen_empty hc)
    have hb : splitValue M k j := ⟨lt_of_not_ge low,hc⟩
    have h : side (depth a g) ≤ side (k+1) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    rw [side_next] at h
    apply Count.branch (by linarith [depth_eq a g])
    intro x y
    rw [← next_center,← side_next,show 128*side k/2 = 128*side (k+1) by rw [side_next]; ring]
    exact ih _ (by omega) _ (descend hj hb x y)

end CertifiedRoots.AllRoots.Traversal
