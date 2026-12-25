import CertifiedRoots.DyadicRecovery.Transfer
import CertifiedRoots.DyadicRecovery.LiftBlocks

/-!
# Proportional coefficient blocks

The index `s * j + i` has a unique decomposition into a block number and a
position. This gives exact multiplicativity of both coefficient gauges.
Here the upper row can include the scalar `1/c`. Degrees in the gauges
include the last index, including when that coefficient is zero.
-/

noncomputable section

namespace CertifiedRoots.Bounds
open Finset Polynomial DyadicRecovery

variable {s t : ℕ} {r ε : ℝ} {f g : ℂ[X]}

def peak (n : ℕ) (r : ℝ) (p : ℂ[X]) : ℝ :=
  (range (n+1)).sup' (nonempty_range_iff.mpr (by omega)) fun i => ‖p.coeff i‖ * r^i

lemma le_peak {i n : ℕ} (hi : i ≤ n) (r : ℝ) (f : ℂ[X]) :
    ‖f.coeff i‖ * r^i ≤ peak n r f :=
  le_sup' (fun j => ‖f.coeff j‖ * r^j) (mem_range.mpr (Nat.lt_succ_of_le hi))

lemma peak_le {n : ℕ} {a : ℝ} (h : ∀ i ≤ n, ‖f.coeff i‖ * r^i ≤ a) :
    peak n r f ≤ a :=
  sup'_le _ _ fun i hi => h i (Nat.le_of_lt_succ (mem_range.mp hi))

lemma peak_attained (n : ℕ) (r : ℝ) (f : ℂ[X]) :
    ∃ i ≤ n, peak n r f = ‖f.coeff i‖ * r^i := by
  obtain ⟨i,hi,h⟩ := exists_mem_eq_sup' (s := range (n+1)) (nonempty_range_iff.mpr (by omega))
      (fun i => ‖f.coeff i‖ * r^i)
  exact ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),h⟩

lemma peak_nn (n : ℕ) (r : ℝ) (f : ℂ[X]) : 0 ≤ peak n r f := by
  have h := le_peak (Nat.zero_le n) r f
  simpa using (le_trans (by simp) h : (0:ℝ) ≤ peak n r f)

lemma peak_sum (n : ℕ) (hr : 0 ≤ r) (f g : ℂ[X]) :
    peak n r (f+g) ≤ peak n r f + peak n r g := by
  refine peak_le fun i hi => ?_
  rw [coeff_add]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hr i)).trans ?_
  rw [add_mul]
  exact add_le_add (le_peak hi _ _) (le_peak hi _ _)

/-- The right factor is confined to a single block. -/
theorem two_product (hs : 0 < s) (ht : 0 < t) (hf : f.natDegree < s) (g : ℂ[X]) :
    two (s*t-1) (expand ℂ s g*f) = two (t-1) g * two (s-1) f := by
  have hsq : two (s*t-1) (expand ℂ s g*f) ^ 2 = (two (t-1) g * two (s-1) f) ^ 2 := by
    rw [two_sq, mul_pow, two_sq, two_sq, Nat.sub_add_cancel hs, Nat.sub_add_cancel ht,
      Nat.sub_add_cancel (Nat.mul_pos hs ht)]
    exact LiftBlocks.blocks hs hf g t
  exact (sq_eq_sq₀ (two_nonneg _ _) (mul_nonneg (two_nonneg _ _) (two_nonneg _ _))).mp hsq

lemma weighted_slot (hs : 0 < s) (hf : f.natDegree < s) (g : ℂ[X]) (j i : ℕ)
    (hi : i < s) (r : ℝ) :
    ‖(expand ℂ s g*f).coeff (s*j+i)‖ * r^(s*j+i) =
      (‖g.coeff j‖ * (r^s)^j) * (‖f.coeff i‖ * r^i) := by
  rw [LiftBlocks.one_slot hs hf g j i hi, norm_mul, pow_add, pow_mul]
  ring

/-- Exact multiplicativity at every variable scale. -/
theorem peak_product (hs : 0 < s) (ht : 0 < t) (hf : f.natDegree < s)
    (g : ℂ[X]) (hr : 0 ≤ r) :
    peak (s*t-1) r (expand ℂ s g*f) = peak (t-1) (r^s) g * peak (s-1) r f := by
  have hst := Nat.mul_pos hs ht
  apply le_antisymm
  · refine peak_le fun k hk => ?_
    have hi := Nat.mod_lt k hs
    have hj := (Nat.div_lt_iff_lt_mul hs).mpr (show k < t*s by rw [mul_comm]; omega)
    conv_lhs => rw [← Nat.div_add_mod k s]
    rw [weighted_slot hs hf g _ _ hi]
    exact mul_le_mul (le_peak (by omega) _ _) (le_peak (by omega) _ _)
      (by positivity) (peak_nn ..)
  · obtain ⟨j,hj,ej⟩ := peak_attained (t-1) (r^s) g
    obtain ⟨i,hi,ei⟩ := peak_attained (s-1) r f
    rw [ej,ei,← weighted_slot hs hf g _ _ (by omega)]
    have h := Nat.mul_le_mul_left s (show j+1 ≤ t by omega)
    rw [Nat.mul_succ] at h
    exact le_peak (by omega) _ _

end CertifiedRoots.Bounds

namespace CertifiedRoots.Bounds
open Finset Polynomial DyadicRecovery

variable {n s t : ℕ} {ε δ : ℝ} {p q u f g F G : ℂ[X]}

/-- Both relative errors, expressed with a family of weighted maxima. -/
structure Accurate (n : ℕ) (p q : ℂ[X]) (ε : ℝ) : Prop where
  nn : 0 ≤ ε
  two_le : two n (q-p) ≤ ε * two n p
  radial : ∀ r : ℝ, 0 < r → peak n r (q-p) ≤ ε * peak n r p

private lemma grow (a : ℂ[X] → ℝ) (h : ∀ x y, a (x+y) ≤ a x + a y)
    (e : a (q-p) ≤ ε * a p) : a q ≤ (1+ε) * a p := by
  calc
    a q = a (p + (q - p)) := by rw [add_comm, sub_add_cancel]
    _ ≤ a p + a (q-p) := h _ _
    _ ≤ (1+ε) * a p := by linarith

private lemma chain (a : ℂ[X] → ℝ) (h : ∀ x y, a (x+y) ≤ a x + a y)
    (hd : 0 ≤ δ) (e : a (q-p) ≤ ε * a p) (d : a (u-q) ≤ δ * a q) :
    a (u-p) ≤ ((1+ε)*(1+δ)-1)*a p := by
  have hu := d.trans (mul_le_mul_of_nonneg_left (grow a h e) hd)
  calc
    _ = a ((u-q)+(q-p)) := by rw [sub_add_sub_cancel]
    _ ≤ a (u-q) + a (q-p) := h _ _
    _ ≤ _ := by linarith

theorem Accurate.chain (h : Accurate n p q ε) (d : Accurate n q u δ) :
    Accurate n p u ((1+ε)*(1+δ)-1) := by
  refine ⟨by nlinarith [h.nn,d.nn,mul_nonneg h.nn d.nn],
    Bounds.chain _ (two_add n) d.nn h.two_le d.two_le, fun r hr => ?_⟩
  exact Bounds.chain _ (peak_sum n hr.le) d.nn (h.radial r hr) (d.radial r hr)

private lemma tensor (s : ℕ) (hf : f.natDegree < s) (hF : F.natDegree < s)
    (a b c : ℂ[X] → ℝ) (ha : ∀ x y, a (x+y) ≤ a x + a y)
    (hb : ∀ x y, b (x+y) ≤ b x + b y)
    (nb : ∀ x, 0 ≤ b x) (nc : ∀ x, 0 ≤ c x)
    (hm : ∀ {x : ℂ[X]}, x.natDegree < s → ∀ y, a (expand ℂ s y * x) = c y * b x)
    (hd : 0 ≤ δ)
    (e : b (F-f) ≤ ε*b f) (d : c (G-g) ≤ δ*c g) :
    a (expand ℂ s G * F - expand ℂ s g * f) ≤
      ((1+ε)*(1+δ)-1) * a (expand ℂ s g * f) := by
  have hsub : (F-f).natDegree < s :=
    (natDegree_sub_le _ _).trans_lt (max_lt hF hf)
  have hg : a (expand ℂ s G * F - expand ℂ s g * f) ≤
      a (expand ℂ s (G-g)*F) + a (expand ℂ s g*(F-f)) := by
    refine le_trans ?_ (ha _ _)
    rw [map_sub]
    apply le_of_eq
    congr 1
    ring
  rw [hm hF, hm hsub] at hg
  rw [hm hf]
  refine hg.trans ?_
  have h₁ := mul_le_mul d (grow _ hb e) (nb F) (mul_nonneg hd (nc g))
  have h₂ := mul_le_mul_of_nonneg_left e (nc g)
  linarith

/-- The error bound needs no conditioning constant for either factor. -/
theorem Accurate.tensor (hs : 0 < s) (ht : 0 < t)
    (hf : f.natDegree < s) (hF : F.natDegree < s)
    (e : Accurate (s-1) f F ε) (d : Accurate (t-1) g G δ) :
    Accurate (s*t-1) (expand ℂ s g*f) (expand ℂ s G*F) ((1+ε)*(1+δ)-1) := by
  refine ⟨by nlinarith [e.nn,d.nn,mul_nonneg e.nn d.nn], ?_, fun r hr => ?_⟩
  · exact Bounds.tensor s hf hF _ _ _ (two_add _) (two_add _) (two_nonneg _)
      (two_nonneg _) (fun hx y => two_product hs ht hx y) d.nn e.two_le d.two_le
  · exact Bounds.tensor s hf hF _ _ _ (peak_sum _ hr.le) (peak_sum _ hr.le)
      (peak_nn _ _) (peak_nn _ _) (fun hx y => peak_product hs ht hx y hr.le)
      d.nn (e.radial r hr) (d.radial (r^s) (by positivity))

end CertifiedRoots.Bounds

namespace CertifiedRoots.Bounds
open Finset Polynomial DyadicRecovery TropicalStage1 FastStage2

variable {n : ℕ} {ε : ℝ} {p q : ℂ[X]}

/-- A sufficient screen for both errors, including zeros inside a block.
`A` is any set of coefficients with modulus at least the endpoint floor.
`m` compensates for the size of this set when bounding the Euclidean norm. -/
theorem screen {H m : ℝ} {A : Finset ℕ} (he : 0 ≤ ε) (hH : 0 ≤ H) (hm : m ≤ 1)
    (h₀ : H ≤ ‖p.coeff 0‖) (hₙ : H ≤ ‖p.coeff n‖)
    (ha : A ⊆ range (n+1)) (hl : ∀ i ∈ A, H ≤ ‖p.coeff i‖)
    (hc : ((n:ℝ)+1)*m^2 ≤ A.card)
    (hd : ∀ i ≤ n, ‖(q-p).coeff i‖ ≤ ε*H*m) : Accurate n p q ε := by
  refine ⟨he, ?_, fun r hr => ?_⟩
  · have h₁ : (A.card:ℝ)*H^2 ≤ two n p ^ 2 := by
      rw [two_sq, ← nsmul_eq_mul, ← sum_const]
      apply le_trans (b := ∑ i ∈ A, ‖p.coeff i‖^2)
      · exact sum_le_sum fun i hi => pow_le_pow_left₀ hH (hl i hi) _
      · exact sum_le_sum_of_subset_of_nonneg ha fun _ _ _ => sq_nonneg _
    have h₂ : two n (q-p)^2 ≤ (ε * two n p)^2 := by
      rw [two_sq]
      calc
        _ ≤ ∑ _i ∈ range (n+1), (ε*H*m)^2 :=
          sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hd i
            (Nat.le_of_lt_succ (mem_range.mp hi))) _
        _ = ε^2 * ((((n:ℝ)+1)*m^2)*H^2) := by
          rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
          ring
        _ ≤ ε^2 * (two n p)^2 := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right hc (sq_nonneg H)).trans h₁) (sq_nonneg _)
        _ = _ := (mul_pow _ _ _).symm
    exact (sq_le_sq₀ (two_nonneg _ _) (mul_nonneg he (two_nonneg _ _))).mp h₂
  · refine peak_le fun i hi => ?_
    have hh : H*r^i ≤ peak n r p := by
      rcases le_total r 1 with hr1 | hr1
      · have h := le_peak (Nat.zero_le n) r p
        rw [pow_zero, mul_one] at h
        exact (mul_le_of_le_one_right hH (pow_le_one₀ hr.le hr1)).trans (h₀.trans h)
      · exact (mul_le_mul hₙ (pow_le_pow_right₀ hr1 hi) (by positivity)
          (norm_nonneg _)).trans (le_peak (le_refl n) r p)
    have h' := (hd i hi).trans (mul_le_of_le_one_right (mul_nonneg he hH) hm)
    exact (mul_le_mul_of_nonneg_right h' (pow_nonneg hr.le i)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh he)

/-- Every supporting line of the log envelope yields a usable radius.
This also handles either endpoint without requiring nonzero interior entries. -/
lemma supporting {g : ℕ → ℝ} (hg : IsDiscreteConcave n g) {k : ℕ} (hk : k ≤ n) :
    ∃ l : ℝ, ∀ i ≤ n, g i + i*(-l) ≤ g k + k*(-l) := by
  let l := if k = 0 then g 1 - g 0 else g k - g (k-1)
  refine ⟨l,fun i hi => ?_⟩
  rcases lt_trichotomy i k with hik | rfl | hki
  · have hs : l ≤ g k - g (k-1) := by simp [l, show k ≠ 0 by omega]
    have h := concave_left_slope hg hk (by omega) hs i k hik.le le_rfl
    rw [Nat.cast_sub hik.le] at h
    linarith
  · exact le_rfl
  · have hs : g (k+1) - g k ≤ l := by
      by_cases hz : k = 0
      · simp [l,hz]
      · have h := hg (k-1) (by omega)
        rw [show k-1+2 = k+1 by omega, show k-1+1 = k by omega] at h
        simpa only [l,ite_eq_right hz] using h
    have h := concave_right_slope hg (by omega) hs k i le_rfl hki.le hi
    rw [Nat.cast_sub hki.le] at h
    linarith

theorem Accurate.near {g : ℕ → ℝ} (h : Accurate n p q ε) (hg : IsDiscreteConcave n g)
    (ha : ∀ i ≤ n, ‖p.coeff i‖ ≤ Real.exp (g i)) : Near n g p q ε := by
  refine ⟨h.nn,h.two_le,fun k hk => ?_⟩
  obtain ⟨l,hl⟩ := supporting hg hk
  let r := Real.exp (-l)
  have hr : 0 < r := Real.exp_pos _
  have hpeak : peak n r p ≤ Real.exp (g k)*r^k := by
    refine peak_le fun i hi => ?_
    refine (mul_le_mul_of_nonneg_right (ha i hi) (pow_nonneg hr.le _)).trans ?_
    dsimp only [r]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (hl i hi)
  apply (mul_le_mul_iff_left₀ (pow_pos hr k)).mp
  rw [mul_assoc]
  exact (le_peak hk r (q-p)).trans ((h.radial r hr).trans
    (mul_le_mul_of_nonneg_left hpeak h.nn))

/-- Conversely, when `g` is the smallest concave log majorant, every term
of its exponential is a lower bound on the normalized radial maximum. -/
theorem of_envelope {g : ℕ → ℝ} (h : Near n g p q ε)
    (hmin : ∀ r : ℝ, 0 < r → ∀ i ≤ n, Real.exp (g i)*r^i ≤ peak n r p) :
    Accurate n p q ε := by
  refine ⟨h.nonneg,h.norm,fun r hr => peak_le fun i hi => ?_⟩
  refine (mul_le_mul_of_nonneg_right (h.env i hi) (pow_nonneg hr.le i)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hmin r hr i hi) h.nonneg

end CertifiedRoots.Bounds

namespace CertifiedRoots.Bounds
open Finset Polynomial DyadicRecovery TropicalStage1 FastStage2

variable {n s t T : ℕ} {ε : ℝ} {p q : ℂ[X]}

lemma two_scale (n : ℕ) (a : ℂ) (p : ℂ[X]) :
    two n (C a * p) = ‖a‖ * two n p := by
  apply (sq_eq_sq₀ (two_nonneg _ _) (mul_nonneg (norm_nonneg _) (two_nonneg _ _))).mp
  rw [two_sq,mul_pow,two_sq,mul_sum]
  exact sum_congr rfl fun i _ => by rw [coeff_C_mul,norm_mul,mul_pow]

lemma peak_scale (n : ℕ) (r : ℝ) (a : ℂ) (p : ℂ[X]) :
    peak n r (C a * p) = ‖a‖ * peak n r p := by
  apply le_antisymm
  · refine peak_le fun i hi => ?_
    rw [coeff_C_mul,norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_peak hi _ _) (norm_nonneg _)
  · obtain ⟨i,hi,he⟩ := peak_attained n r p
    rw [he,← mul_assoc,← norm_mul,← coeff_C_mul]
    exact le_peak hi r _

theorem Accurate.scale (h : Accurate n p q ε) (a : ℂ) :
    Accurate n (C a * p) (C a * q) ε := by
  refine ⟨h.nn,?_,fun r hr => ?_⟩
  · rw [← mul_sub,two_scale,two_scale,mul_left_comm ε]
    exact mul_le_mul_of_nonneg_left h.two_le (norm_nonneg _)
  · rw [← mul_sub,peak_scale,peak_scale,mul_left_comm ε]
    exact mul_le_mul_of_nonneg_left (h.radial r hr) (norm_nonneg _)

lemma budget (he : 0 ≤ ε) (h₁ : ε ≤ 1) :
    (1+ε/16)^3-1 ≤ ε/4 := by
  have h₂ := mul_le_of_le_one_right he h₁
  have h₃ := mul_le_of_le_one_right (mul_nonneg he he) h₁
  linarith

/-- Move from a joint coefficient bound to displaced factors at unchanged
leading coefficient. Every point has its own index, even at a collision. -/
theorem displace (hn : 0 < n) (ht : n < 2^T) (he : 0 < ε) (h₁ : ε ≤ 1)
    {g : ℕ → ℝ} (hg : IsDiscreteConcave n g) (ha : ∀ k ≤ n, ‖p.coeff k‖ ≤ Real.exp (g k))
    (z u : Fin n → ℂ) (hz : ∀ i, z i ≠ 0)
    (hd : ∀ i, ‖u i-z i‖ ≤ ε/(2:ℝ)^(2*T+5) * ‖z i‖)
    (h : Accurate n p (prodPoly (p.coeff n) z) ((1+ε/16)^3-1)) :
    Near n g p (prodPoly (p.coeff n) u) ε := by
  have a := paired_product hn hg _ ha _ z u hz (by positivity) hd (h.near hg ha) univ
  simp only [mem_univ, ↓reduceIte, card_univ, Fintype.card_fin] at a
  have hnt : (n:ℝ)+1 ≤ 2^T := by exact_mod_cast Nat.succ_le_of_lt ht
  apply a.mono
  calc
    _ ≤ (1+((1+ε/16)^3-1))*(1+↑(n+1 : ℕ)*(ε/(2:ℝ)^(2*T+5)))^(n+1)-1 := by
      rw [Nat.cast_succ]
      have hnn := h.nn
      gcongr
      all_goals first | omega | exact le_add_of_nonneg_right (by positivity)
    _ ≤ ε := by
      apply le_of_lt
      apply whole_list (n+1) he h₁ h.nn (by positivity) (budget he.le h₁)
      rw [Nat.cast_succ, pow_add, mul_comm 2 T, pow_mul]
      calc
        _ ≤ ((2:ℝ)^T)^2 * (ε/(((2:ℝ)^T)^2*2^5)) := by gcongr
        _ ≤ ε/4 := by field_simp; linarith

/-- Joint certificate for the block algorithm. The four rows `f,F` and
`h,H` are the input and output polynomials of the two compressed solves.
`c` is the reciprocal pivot. `factor` identifies the unrounded product. -/
theorem proportional (hs : 0 < s) (ht : 0 < t) (hn : 0 < n) (hn' : n = s*t-1)
    (hb : n < 2^T) (he : 0 < ε) (h₁ : ε ≤ 1)
    {g : ℕ → ℝ} (hg : IsDiscreteConcave n g) (ha : ∀ k ≤ n, ‖p.coeff k‖ ≤ Real.exp (g k))
    {f F h H : ℂ[X]} (hf : f.natDegree < s) (hF : F.natDegree < s) (c : ℂ)
    (screened : Accurate n p (C c * (expand ℂ s h * f)) (ε/16))
    (low : Accurate (s-1) f F (ε/16)) (high : Accurate (t-1) h H (ε/16))
    (z u : Fin n → ℂ) (hz : ∀ i, z i ≠ 0)
    (hd : ∀ i, ‖u i-z i‖ ≤ ε/(2:ℝ)^(2*T+5) * ‖z i‖)
    (factor : prodPoly (p.coeff n) z = C c * (expand ℂ s H * F)) :
    Near n g p (prodPoly (p.coeff n) u) ε := by
  apply displace hn hb he h₁ hg ha z u hz hd
  rw [factor]
  have join := (Accurate.tensor hs ht hf hF low high).scale c
  rw [← hn'] at join
  convert screened.chain join using 1
  ring

/-- The logarithmic factor in the *compressed* solves fits the linear
budget even at a limiting admissible width. -/
theorem block_work (hs : T ≤ s) (ht : T ≤ t) : (s+t)*T ≤ 2*(s*t) := by
  rw [add_mul, two_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left s ht)
    ((Nat.mul_le_mul_left t hs).trans_eq (Nat.mul_comm _ _))

end CertifiedRoots.Bounds
