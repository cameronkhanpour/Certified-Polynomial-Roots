import CertifiedRoots.DyadicRecovery.Spread
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A sector with separated real and imaginary projections

This is an output-size bound on any explicit list satisfying the
coefficient norm target. The points are free to be non-dyadic. A set
of possible short codes can be chosen separately for each coordinate.
-/

namespace CertifiedRoots.DyadicRecovery.Spread

open Polynomial Finset Real
noncomputable section

def unit (n : ℕ) : ℂ := Complex.exp (2 * π * Complex.I / n)
def angle (n t : ℕ) : ℝ := 2*π*t/n
def sector (n : ℕ) : Finset ℕ := Ioc (n/12) (n/6)
def central (θ : ℝ) : Prop := π/6 ≤ θ ∧ θ ≤ π/3
def middle (x : ℝ) : Prop := 1/4 < x ∧ x < 1

variable {n i j : ℕ} {x y u v : ℝ}

lemma central.complement (h : central x) : central (π/2-x) :=
  ⟨by linarith [h.2],by linarith [h.1]⟩

lemma centered (hn : 0 < n) (hi : i ∈ sector n) : central (angle n i) := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  have h₁ : (n:ℝ) ≤ 12*i := by exact_mod_cast (show n ≤ 12*i by omega)
  have h₂ : 6*(i:ℝ) ≤ n := by exact_mod_cast (show 6*i ≤ n by omega)
  have hp : 0 < (n:ℝ) := by positivity
  unfold angle central
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · linarith [mul_le_mul_of_nonneg_left h₁ pi_pos.le]
  · linarith [mul_le_mul_of_nonneg_left h₂ pi_pos.le]

lemma angular_gap (hn : 0 < n) (h : i < j) :
    2*π/n ≤ angle n j-angle n i := by
  have hs : (i:ℝ)+1 ≤ j := by exact_mod_cast h
  unfold angle
  rw [← sub_div]
  exact div_le_div_of_nonneg_right
    (by linarith [mul_le_mul_of_nonneg_left hs pi_pos.le]) (by positivity)

lemma projection (hn : 0 < n) (hx : central x) (hy : central y)
    (h : 2*π/n ≤ y-x) :
    2/(n:ℝ) ≤ sin y-sin x := by
  have hxy : 0 ≤ (y-x)/2 := by linarith [show 0 < 2*π/n by positivity]
  have hh := mul_le_sin hxy (by linarith [hy.2,hx.1,pi_pos])
  have hs : 2/(n:ℝ) ≤ sin ((y-x)/2) := by
    refine le_trans ?_ hh
    calc
      _ = 2/π * ((2*π/n)/2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hc := cos_le_cos_of_nonneg_of_le_pi (x:=(y+x)/2)
    (by linarith [hx.1,hy.1,pi_pos]) (by linarith [pi_pos] : π/3 ≤ π)
    (by linarith [hx.2,hy.2])
  rw [cos_pi_div_three] at hc
  rw [sin_sub_sin]
  nlinarith [mul_le_mul hs hc (by norm_num) (by linarith [pi_pos, show 0 < 2/(n:ℝ) by positivity])]

lemma middle_value (hn : 128 ≤ n) (hx : central x)
    (hu : |u-sin x| ≤ radius n) : middle u := by
  have hlo := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos] : -(π/2) ≤ π/6)
    (by linarith [hx.2,pi_pos]) hx.1
  have hhi := sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1,pi_pos] : -(π/2) ≤ x)
    (by linarith [pi_pos]) hx.2
  rw [sin_pi_div_six] at hlo
  rw [sin_pi_div_three] at hhi
  have hr : radius n ≤ 1/512 := by
    unfold radius
    exact one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 512 ≤ 4*n by omega))
  have h₃ : √3 ≤ 7/4 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  obtain ⟨hl,hh⟩ := abs_le.mp hu
  exact ⟨by linarith,by linarith⟩

lemma project_order (hn : 0 < n) (hx : central x) (hy : central y)
    (h : 2*π/n ≤ y-x) (hu : |u-sin x| ≤ radius n) (hv : |v-sin y| ≤ radius n) :
    u < v := by
  have hr : 2*radius n < 2/(n:ℝ) := by
    unfold radius
    field_simp
    norm_num
  linarith [projection hn hx hy h,(abs_le.mp hu).2,(abs_le.mp hv).1]

lemma position (n t : ℕ) :
    (unit n^t).re = sin (π/2-angle n t) ∧ (unit n^t).im = sin (angle n t) := by
  have he : (t:ℂ)*(2*π*Complex.I/n) = (angle n t:ℂ)*Complex.I := by
    unfold angle
    push_cast
    ring
  rw [unit,← Complex.exp_nat_mul,he,Complex.exp_mul_I,← Complex.ofReal_sin,
    ← Complex.ofReal_cos,sin_pi_div_two_sub]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  constructor <;> ring

lemma components {z : ℂ} (h : ‖z-unit n^i‖ < radius n) :
    |z.re-sin (π/2-angle n i)| ≤ radius n ∧ |z.im-sin (angle n i)| ≤ radius n := by
  rw [← (position n i).1,← (position n i).2]
  exact ⟨(Complex.abs_re_le_norm (z-unit n^i)).trans h.le,
    (Complex.abs_im_le_norm (z-unit n^i)).trans h.le⟩

lemma across (hn : 0 < n) (hi : i ∈ sector n) (hj : j ∈ sector n) (h : i < j)
    {z w : ℂ} (hz : ‖z-unit n^i‖ < radius n) (hw : ‖w-unit n^j‖ < radius n) :
    w.re < z.re ∧ z.im < w.im := by
  have hx := centered hn hi
  have hy := centered hn hj
  have ha := angular_gap hn h
  exact ⟨project_order hn hy.complement hx.complement (by linarith)
            (components hw).1 (components hz).1,
    project_order hn hx hy ha (components hz).2 (components hw).2⟩

lemma not_many {s : Finset ℕ} {f : ℕ → ℝ} (hs : Set.InjOn f s)
    (A : Finset ℝ) : (s.filter fun t => f t ∈ A).card ≤ A.card := by
  refine card_le_card_of_injOn f (fun _ h => (mem_filter.mp h).2) ?_
  exact hs.mono (fun _ h => (mem_filter.mp h).1)

/-- Given arbitrary small real and imaginary dictionaries, at least
n/32 different roots have both coordinates strictly between 1/4 and 1
and avoid the corresponding dictionaries. -/
theorem many (hn : 128 ≤ n)
    (D : ℂ[X]) (hD : D.natDegree < n) {ε : ℝ} (he : 0 ≤ ε) (ht : ε ≤ 1/1024)
    (herr : (∑ k ∈ range n, ‖D.coeff k‖^2) ≤ 2*ε^2)
    (A B : Finset ℝ) (hA : 64*A.card ≤ n) (hB : 64*B.card ≤ n) :
    ∃ Z : Finset ℂ, n ≤ 32*Z.card ∧ ∀ z ∈ Z,
      z^n-1+D.eval z = 0 ∧ middle z.re ∧ middle z.im ∧ z.re ∉ A ∧ z.im ∉ B := by
  classical
  have hn' : 0 < n := by omega
  have hn₀ : (0:ℝ) < n := by positivity
  have hw : IsPrimitiveRoot (unit n) n := Complex.isPrimitiveRoot_exp n hn'.ne'
  obtain ⟨bad,hbad,rest⟩ := missing hn' hw D hD he herr
  have hb : 1024*bad.card ≤ 12*n := by
    exact_mod_cast (show (1024:ℝ)*bad.card ≤ 12*n by
      linarith [mul_le_mul_of_nonneg_left ht hn₀.le])
  let s := sector n \ bad
  have shape : (sector n).card = n/6-n/12 := Nat.card_Ioc ..
  have count : n ≤ 16*s.card := by
    have := card_le_card_sdiff_add_card (s:=sector n) (t:=bad)
    unfold s
    omega
  have take (t : ℕ) (h : t ∈ s) := mem_sdiff.mp h
  have aux (t : ℕ) (h : t ∈ s) :
      ∃ z : ℂ, ‖z-unit n^t‖ < radius n ∧ z^n-1+D.eval z = 0 := by
    have ht := (mem_Ioc.mp (take t h).1).2
    exact rest t (by omega) (take t h).2
  choose! f hf hz using aux
  have unique (i j : ℕ) (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
      (f i).re ≠ (f j).re ∧ (f i).im ≠ (f j).im := by
    rcases lt_or_gt_of_ne hne with h|h
    · have hp := across hn' (take i hi).1 (take j hj).1 h (hf i hi) (hf j hj)
      exact ⟨hp.1.ne',hp.2.ne⟩
    · have hp := across hn' (take j hj).1 (take i hi).1 h (hf j hj) (hf i hi)
      exact ⟨hp.1.ne,hp.2.ne'⟩
  have inj₁ : Set.InjOn (fun i => (f i).re) s :=
    fun i hi j hj h => Classical.byContradiction fun hn => (unique i j hi hj hn).1 h
  have inj₂ : Set.InjOn (fun i => (f i).im) s :=
    fun i hi j hj h => Classical.byContradiction fun hn => (unique i j hi hj hn).2 h
  let a := s.filter fun i => (f i).re ∈ A
  let b := s.filter fun i => (f i).im ∈ B
  let u := s \ (a ∪ b)
  have hu : n ≤ 32*u.card := by
    have h₁ : a.card ≤ A.card := not_many inj₁ A
    have h₂ : b.card ≤ B.card := not_many inj₂ B
    have h₃ := card_union_le a b
    have h₄ := card_le_card_sdiff_add_card (s:=s) (t:=a ∪ b)
    unfold u
    omega
  have hinj : Set.InjOn f u := by
    intro i hi j hj h
    exact inj₁ (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 (congrArg Complex.re h)
  refine ⟨u.image f,by rwa [card_image_of_injOn hinj],?_⟩
  intro z h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨his,hab⟩ := mem_sdiff.mp hi
  have hθ := centered hn' (take i his).1
  have hc := components (hf i his)
  exact ⟨hz i his,middle_value hn hθ.complement hc.1,middle_value hn hθ hc.2,
    fun h => hab (mem_union_left b (mem_filter.mpr ⟨his,h⟩)),
    fun h => hab (mem_union_right a (mem_filter.mpr ⟨his,h⟩))⟩

end
end CertifiedRoots.DyadicRecovery.Spread
