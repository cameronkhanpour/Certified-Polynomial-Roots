import CertifiedRoots.AllRoots.Centers

/-! Cost of short probes after the top level. This bounds the sum of
the actual geometric potentials, including their constant terms. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Work
open Finset DyadicRecovery.Plan
open scoped Classical
variable {a : Input} {g m : ℕ}

lemma weight_one (a : Input) (g k : ℕ) : 1 ≤ weight a g k :=
  one_le_pow₀ (by simp)

private lemma wide (b : Pass (a.degree g)) (k : ℕ) (z : ℂ) :
    (((centers b k).filter fun c => dist c z ≤ 256*(weight a g k*radius k)).card:ℝ)
      ≤ 32769^2*(weight a g k)^2 := by
  let w := (1+h a g k)^6
  have eq : weight a g k = (w:ℝ) := by simp [w,weight]
  have hw : 1 ≤ w := by exact_mod_cast (eq ▸ weight_one a g k : 1 ≤ (w:ℝ))
  rw [eq,show 256*((w:ℝ)*radius k) = (↑(16384*w:ℕ):ℝ)*(2*Traversal.side k) by
    unfold radius; push_cast; ring]
  refine (Nat.cast_le.mpr (disk_count b k z _)).trans ?_
  have le : 2*(16384*w)+1 ≤ 32769*w := by omega
  exact_mod_cast (show (2*(16384*w)+1)^2 ≤ 32769^2*w^2 by
    rw [← mul_pow]; exact Nat.pow_le_pow_left le 2)

private lemma tight (b : Pass (a.degree g)) (k : ℕ) (z : ℂ) :
    (((centers b k).filter fun c => dist c z ≤ 41*radius k).card:ℝ) ≤ 5249^2 := by
  rw [show 41*radius k = (↑(2624:ℕ):ℝ)*(2*Traversal.side k) by
    unfold radius; push_cast; ring]
  exact_mod_cast disk_count b k z 2624

def massConstant := (35000:ℝ)*2^18 * series 18
def probeConstant := (2^25+32769^2)*massConstant + 29*(4*5249^2)
lemma mass_nonneg : 0 ≤ massConstant := by unfold massConstant; have := series_pos 18; positivity
lemma probe_nonneg : 0 ≤ probeConstant := by unfold probeConstant; have := mass_nonneg; positivity

lemma weight_sum (hv : a.Valid g) (hm : m ≤ a.m g+7) :
    ∑ i ∈ range m, weight a g (i+1)^3 ≤ massConstant * a.L := by
  have h := weights hv m hm
  rw [sum_range_succ'] at h
  unfold massConstant
  linarith [pow_nonneg (zero_le_one.trans (weight_one a g 0)) 3]

def probes (a : Input) (g m : ℕ) (b : Pass (a.degree g)) :=
  ∑ i ∈ range m, ∑ c ∈ centers b (i+1),
    (weight a g (i+1) + ∑ k : Fin (zeros b).length,
      weight a g (i+1) * DyadicRecovery.Charge.weight (radius (i+1)) (dist c ((zeros b).get k)))

theorem probes_le (hv : a.Valid g) (hm : m ≤ a.m g+7) (b : Pass (a.degree g)) :
    probes a g m b ≤ probeConstant * (a.degree g * (a.L:ℝ)) := by
  have hw := weight_sum hv hm
  have hd : (a.degree g:ℝ) ≤ 29*(a.L:ℝ) := by exact_mod_cast hv.short
  have hz : ((zeros b).length:ℝ) ≤ a.degree g := by exact_mod_cast zeros_le b
  have ht := DyadicRecovery.Charge.all univ (zeros b).get (fun i => centers b (i+1)) m
    (fun i => radius (i+1)) (fun i => weight a g (i+1))
    (A:=32769^2) (B:=5249^2) (by norm_num)
    (fun i => mul_pos (by norm_num) (Traversal.side_pos _)) (fun _ => weight_one ..)
    (fun i => by simp only [radius,Traversal.side_next]; ring)
    (fun i => weight_mono a g (Nat.le_succ _))
    (fun i _ => near b i) (fun _ _ _ _ => wide b _ _) (fun _ _ _ _ => tight b _ _)
  simp only [card_univ,Fintype.card_fin] at ht
  unfold probes
  simp_rw [sum_add_distrib]
  refine (add_le_add (b:= (2:ℝ)^25 * a.degree g *
    (∑ i ∈ range m, weight a g (i+1)^3)) ?_ ht).trans ?_
  · rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [sum_const,nsmul_eq_mul]
    have h := card_image_le (f:=Traversal.center (i+1)) (s:=Traversal.cells b.f (i+1))
    exact mul_le_mul (by exact_mod_cast h.trans (count_level b (a.degree_bound g).1 _))
      (le_self_pow₀ (weight_one ..) (by decide)) (zero_le_one.trans (weight_one ..)) (by positivity)
  · have := mass_nonneg
    have h0 : 0 ≤ ∑ i ∈ range m, weight a g (i+1)^3 :=
      sum_nonneg fun _ _ => pow_nonneg (zero_le_one.trans (weight_one ..)) _
    refine le_trans (b:=2^25 * (a.degree g:ℝ) * (massConstant * a.L) +
       a.degree g * (32769^2 * (massConstant * a.L) + 29*(a.L:ℝ)*(4*5249^2))) ?_ ?_
    · exact add_le_add (mul_le_mul_of_nonneg_left hw (by positivity))
        (mul_le_mul hz (add_le_add (mul_le_mul_of_nonneg_left hw (by positivity))
          (mul_le_mul_of_nonneg_right (hz.trans hd) (by positivity))) (by positivity) (by positivity))
    · unfold probeConstant; exact le_of_eq (by ring)

end CertifiedRoots.AllRoots.Work
