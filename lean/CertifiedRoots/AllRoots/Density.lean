import CertifiedRoots.AllRoots.Certificates

/-! Prefix and suffix tests. The reciprocal-radius branch reverses
only the finite index set and pays for no coefficients beyond n. -/
noncomputable section
namespace CertifiedRoots.AllRoots
open Finset Polynomial DyadicRecovery.Rows
variable {n : ℕ} {p q : ℂ[X]} {D B K R : ℝ}

private theorem density_side (s : Finset ℕ) (hs : s ⊆ range (n+1))
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (cap : ∀ i ≤ n, ‖(q-p).coeff i‖ ≤ D*B)
    (f : ℕ → ℕ) (hf : ∀ i ≤ n, f i ≤ n) (inv : ∀ i ≤ n, f (f i) = i)
    {r W : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (hw : 0 ≤ W)
    (scale : ∀ i ≤ n, R^(f i) = W*r^i)
    (mass : ∀ m ≤ n+1, (m:ℝ)*B ≤ K * ∑ i ∈ range m, ‖p.coeff (f i)‖) :
    ∃ a ⊆ range (n+1), a.card = s.card ∧
      ∑ i ∈ s, wt R (q-p) i ≤ D*K*∑ i ∈ a, wt R p i := by
  have inj (b : Finset ℕ) (hb : b ⊆ range (n+1)) : Set.InjOn f b := by
    intro i hi j hj eq
    rw [← inv i (Nat.le_of_lt_succ (mem_range.mp (hb hi))),eq,
      inv j (Nat.le_of_lt_succ (mem_range.mp (hb hj)))]
  have inside (b : Finset ℕ) (hb : b ⊆ range (n+1)) : b.image f ⊆ range (n+1) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (hf _ (Nat.le_of_lt_succ (mem_range.mp (hb hi)))))
  have len : s.card ≤ n+1 := by simpa using card_le_card hs
  have hc := card_image_of_injOn (inj s hs)
  have pre := range_mono len
  refine ⟨_,inside _ pre,(card_image_of_injOn (inj _ pre)).trans (card_range _),?_⟩
  have le := Bounds.CoefficientDensity.subset_bound (s.image f)
    (fun j => ‖p.coeff (f j)‖) (fun j => ‖(q-p).coeff (f j)‖)
    hr hu hB hD (fun j hj => cap _ (hf _ (Nat.le_of_lt_succ (mem_range.mp (inside s hs hj)))))
    (K:=K) (fun m hm => mass m (by omega))
  rw [hc] at le
  have scale_sum (b : Finset ℕ) (hb : b ⊆ range (n+1)) (P : ℂ[X]) :
      ∑ i ∈ b.image f, wt R P i = W * ∑ i ∈ b, r^i * ‖P.coeff (f i)‖ := by
    rw [sum_image (inj b hb),mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [wt,scale i (Nat.le_of_lt_succ (mem_range.mp (hb hi)))]
    ring
  have back : (s.image f).image f = s := by
    rw [image_image]
    exact (image_congr (g:=id) fun i hi => inv _ (Nat.le_of_lt_succ (mem_range.mp (hs hi)))).trans
      image_id
  have h := scale_sum _ (inside s hs) (q-p)
  rw [back] at h
  rw [h,scale_sum _ pre,mul_left_comm (D*K)]
  exact mul_le_mul_of_nonneg_left le hw

/-- Proposition 3.4. In the two-scan test take `D` equal to the
tropical error. The coefficient bound and the two mass conditions
then give the simultaneous bound `D * K`. -/
theorem density (hB : 0 ≤ B) (hD : 0 ≤ D)
    (cap : ∀ i ≤ n, ‖(q-p).coeff i‖ ≤ D*B)
    (pre : ∀ m ≤ n+1, (m:ℝ)*B ≤ K * ∑ i ∈ range m, ‖p.coeff i‖)
    (post : ∀ m ≤ n+1, (m:ℝ)*B ≤ K * ∑ i ∈ range m, ‖p.coeff (n-i)‖) :
    Stable n p q (D*K) := by
  apply of_subsets
  intro R hr s hs
  rcases le_total R 1 with lo | hi
  · exact density_side s hs hB hD cap id (fun _ h => h) (fun _ _ => rfl)
      hr.le lo zero_le_one (fun i _ => by simp) pre
  · refine density_side s hs hB hD cap (fun i => n-i) (by intros; omega)
      (by intros; omega) (inv_nonneg.mpr hr.le) (inv_le_one_of_one_le₀ hi)
      (pow_nonneg hr.le n) ?_ post
    intro i hi
    rw [inv_pow,← div_eq_mul_inv,eq_div_iff (pow_pos hr i).ne',← pow_add,Nat.sub_add_cancel hi]

end CertifiedRoots.AllRoots
