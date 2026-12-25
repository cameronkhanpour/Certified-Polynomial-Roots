import CertifiedRoots.AllRoots.Heights

/-! The radius supremum and free-normalization comparison. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Tropical
open Polynomial DyadicRecovery.Rows
variable {n j : ℕ} {p q : ℂ[X]} {R : ℝ}

def error (n : ℕ) (p q : ℂ[X]) :=
  largest n fun i => ‖(q-p).coeff i‖ / envelope n p i

def scales (n : ℕ) (p q : ℂ[X]) :=
  {x : ℝ | ∃ R, 0 < R ∧ x = peak n (q-p) R / peak n p R}

lemma nonneg (n : ℕ) (p q : ℂ[X]) : 0 ≤ error n p q :=
  le_trans (div_nonneg (norm_nonneg _) ((norm_nonneg _).trans (under (Nat.zero_le n) p)))
    (below (fun i => ‖(q-p).coeff i‖ / envelope n p i) (Nat.zero_le n))

lemma bound (h0 : p.coeff 0 ≠ 0) (hn : p.coeff n ≠ 0) (q : ℂ[X]) (hj : j ≤ n) :
    ‖(q-p).coeff j‖ ≤ error n p q * envelope n p j :=
  (div_le_iff₀ (positive h0 hn hj)).mp (below _ hj)

lemma radius_bound (h0 : p.coeff 0 ≠ 0) (hn : p.coeff n ≠ 0) (q : ℂ[X]) {x : ℝ}
    (hx : x ∈ scales n p q) : x ≤ error n p q := by
  obtain ⟨r,hr,rfl⟩ := hx
  rw [div_le_iff₀ (peak_pos h0 _ _)]
  apply largest_le
  intro i hi
  rw [wt]
  refine (mul_le_mul_of_nonneg_right (bound h0 hn q hi) (pow_pos hr i).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((le_div_iff₀ (pow_pos hr i)).mp (height_le hi p (member _ _ _ hr))) (nonneg ..)

/-- Proposition 3.1. The tropical error is the supremum of the
relative maximum-norm errors over positive variable scales. -/
theorem scale (h0 : p.coeff 0 ≠ 0) (hn : p.coeff n ≠ 0) (q : ℂ[X]) :
    error n p q = sSup (scales n p q) := by
  have h : BddAbove (scales n p q) := ⟨_,fun _ => radius_bound h0 hn q⟩
  have ht (r : ℝ) (hr : 0 < r) : peak n (q-p) r ≤ sSup (scales n p q)*peak n p r :=
    (div_le_iff₀ (peak_pos h0 _ _)).mp (le_csSup h ⟨r,hr,rfl⟩)
  have hu : 0 ≤ sSup (scales n p q) :=
    (div_nonneg ((pos one_pos _ _).trans (below (wt 1 (q-p)) (Nat.zero_le n)))
      (peak_pos h0 n 1).le).trans (le_csSup h ⟨1,one_pos,rfl⟩)
  refine le_antisymm (largest_le _ ?_) (csSup_le ⟨_,1,one_pos,rfl⟩ (fun _ => radius_bound h0 hn q))
  intro i hi
  rw [div_le_iff₀ (positive h0 hn hi)]
  have each (x) (hx : x ∈ heights n p i) : ‖(q-p).coeff i‖ ≤ sSup (scales n p q)*x := by
    obtain ⟨r,hr,b⟩ := hx
    apply le_of_mul_le_mul_right _ (pow_pos hr i)
    rw [mul_assoc]
    exact (below (wt r (q-p)) hi).trans
      ((ht r hr).trans (mul_le_mul_of_nonneg_left (largest_le _ b) hu))
  rcases hu.eq_or_lt with eq|lt
  · obtain ⟨x,hx⟩ := exists_height n i p
    simpa [← eq] using each x hx
  rw [mul_comm,← div_le_iff₀ lt]
  exact le_csInf (exists_height ..) fun x hx =>
    (div_le_iff₀ lt).mpr ((each x hx).trans_eq (mul_comm ..))

def free (n : ℕ) (p q : ℂ[X]) := sInf (Set.range fun z : ℂ => error n p (C z*q))

lemma multiplier (h0 : p.coeff 0 ≠ 0) (hn : p.coeff n ≠ 0)
    (lead : q.coeff n = p.coeff n) (z : ℂ) :
    error n p q / (2+error n p q) ≤ error n p (C z*q) := by
  let v := error n p (C z*q)
  have hv : 0 ≤ v := nonneg ..
  have he := nonneg n p q
  have control : ‖1-z‖ ≤ v := by
    have h := bound h0 hn (C z*q) le_rfl
    rw [leader hn,coeff_sub,coeff_C_mul,lead,← sub_one_mul,norm_mul,norm_sub_rev] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hn)
  have low : 1-v ≤ ‖z‖ := by
    have t := norm_sub_norm_le (1:ℂ) z
    rw [norm_one] at t; linarith
  have side : (1-v)*error n p q ≤ 2*v := by
    rcases le_or_gt 1 v with h|h
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) he).trans (by positivity)
    rw [mul_comm,← le_div_iff₀ (by linarith : 0 < 1-v)]
    apply largest_le
    intro i hi
    have hp := positive h0 hn hi
    rw [div_le_iff₀ hp,div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < 1-v)]
    have eq : z*(q-p).coeff i = (C z*q-p).coeff i + (1-z)*p.coeff i := by
      rw [coeff_sub,coeff_sub,coeff_C_mul]; ring
    calc
      _ ≤ ‖z*(q-p).coeff i‖ := by
        rw [norm_mul,mul_comm]
        exact mul_le_mul_of_nonneg_right low (norm_nonneg ((q-p).coeff i))
      _ ≤ _ := by
        rw [eq]
        refine (norm_add_le ..).trans ?_
        rw [norm_mul]
        exact (add_le_add (bound h0 hn _ hi)
          (mul_le_mul control (under hi p) (norm_nonneg _) hv)).trans_eq (by unfold v; ring)
  rw [div_le_iff₀ (by linarith : 0 < 2+error n p q)]
  change _ ≤ v*_
  linarith

/-- Proposition 3.1. When the leading coefficients agree, allowing a
free multiplier gives an optimum between `E / (2 + E)` and `E`. -/
theorem normalization (h0 : p.coeff 0 ≠ 0) (hn : p.coeff n ≠ 0)
    (lead : q.coeff n = p.coeff n) :
    error n p q / (2+error n p q) ≤ free n p q ∧ free n p q ≤ error n p q := by
  constructor
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨z,rfl⟩
    exact multiplier h0 hn lead z
  · refine csInf_le ⟨0,?_⟩ ⟨1,by simp⟩
    rintro _ ⟨z,rfl⟩; exact nonneg ..

end CertifiedRoots.AllRoots.Tropical
