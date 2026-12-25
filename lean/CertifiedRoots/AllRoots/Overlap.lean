import CertifiedRoots.AllRoots.Normalization
import CertifiedRoots.AllRoots.Density
import CertifiedRoots.DyadicRecovery.ScaleRow

/-! The two-contribution certificate for overlapping blocks. The
residual is tested at every coefficient. In particular no estimate
divides by a possibly cancelled coefficient of the block product. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Overlap
open Finset Polynomial DyadicRecovery.Endpoint
variable {s n : ℕ} {p f g h : ℂ[X]} {F G H τ : ℝ}

def slots (s i : ℕ) := (antidiagonal i).filter fun ab : ℕ × ℕ => ab.1 < 2*s ∧ s ∣ ab.2

lemma two_slots (hs : 0 < s) (i : ℕ) : (slots s i).card ≤ 2 := by
  have attr {x} (hx : x ∈ slots s i) : x.1+x.2 = i ∧ x.1 < 2*s ∧ s ∣ x.2 :=
    ⟨mem_antidiagonal.mp (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  have rem {x} (hx : x ∈ slots s i) : x.1 % s = i % s := by
    obtain ⟨e,_,h⟩ := attr hx
    rw [← e,Nat.add_mod,Nat.mod_eq_zero_of_dvd h,add_zero,Nat.mod_mod]
  rw [← card_range 2]
  apply card_le_card_of_injOn (fun x => x.1/s)
  · exact fun x hx => mem_range.mpr ((Nat.div_lt_iff_lt_mul hs).mpr (attr hx).2.1)
  intro x hx y hy e
  have a := Nat.div_add_mod x.1 s
  have b := Nat.div_add_mod y.1 s
  change x.1/s = y.1/s at e
  rw [e,rem hx] at a
  rw [rem hy] at b
  have := (attr hx).1
  have := (attr hy).1
  exact Prod.ext (by omega) (by omega)

def Cap (f : ℂ[X]) (F : ℝ) := ∀ i, ‖f.coeff i‖ ≤ F

lemma Cap.nonneg (h : Cap f F) : 0 ≤ F := (norm_nonneg _).trans (h 0)

lemma Cap.of_peak (h : ∀ i, peak (f.coeff i) ≤ F) : Cap f (Real.sqrt 2 * F) :=
  fun i => (Complex.norm_le_sqrt_two_mul_max _).trans
    (mul_le_mul_of_nonneg_left (h i) (by positivity))

lemma Cap.tropical (hf : Cap f F) (ht : 0 ≤ τ) (deg : g.natDegree ≤ f.natDegree)
    (e : ∀ i ≤ f.natDegree, ‖(g-f).coeff i‖ ≤ τ * envelope f.natDegree f i) :
    Cap (g-f) (τ*F) := by
  intro i
  by_cases hi : i ≤ f.natDegree
  · refine (e _ hi).trans (mul_le_mul_of_nonneg_left (Tropical.height_le hi f ?_) ht)
    exact ⟨1,one_pos,fun j _ => by simpa [DyadicRecovery.Rows.wt] using hf j⟩
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < i),
    coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i),sub_zero,norm_zero]
  exact mul_nonneg ht hf.nonneg

def block (s : ℕ) (g h : ℂ[X]) := g * expand ℂ s h

lemma block_cap (hs : 0 < s) (hd : g.natDegree < 2*s) (hg : Cap g G) (hh : Cap h H) :
    Cap (block s g h) (2*G*H) := by
  intro i
  rw [block,coeff_mul]
  let v := fun x : ℕ × ℕ => g.coeff x.1 * (expand ℂ s h).coeff x.2
  have eq : ∑ x ∈ slots s i, v x = ∑ x ∈ antidiagonal i, v x := by
    apply sum_filter_of_ne
    intro x _ ne
    unfold v at ne
    constructor
    · by_contra! hx
      simp [coeff_eq_zero_of_natDegree_lt (hd.trans_le hx)] at ne
    · by_contra hx
      simp [coeff_expand hs,hx] at ne
  rw [← eq]
  refine (norm_sum_le ..).trans ?_
  have h : ∀ x ∈ slots s i, ‖v x‖ ≤ G*H := by
    intro x hx
    unfold v
    simp only [norm_mul,coeff_expand hs,(mem_filter.mp hx).2.2,ite_true]
    exact mul_le_mul (hg _) (hh _) (norm_nonneg _) hg.nonneg
  refine (sum_le_card_nsmul _ _ _ h).trans ?_
  rw [nsmul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast two_slots hs i)
    (mul_nonneg hg.nonneg hh.nonneg)

lemma difference {g' h' : ℂ[X]} (hs : 0 < s) (hd : g.natDegree < 2*s)
    (hd' : g'.natDegree ≤ g.natDegree) (hg : Cap g G) (hh : Cap h H)
    (eg : Cap (g'-g) (τ*G)) (eh : Cap (h'-h) (τ*H)) :
    Cap (block s g' h'-block s g h) (2*G*H*(2*τ+τ^2)) := by
  have dg : (g'-g).natDegree < 2*s :=
    (natDegree_sub_le ..).trans_lt (max_lt (hd'.trans_lt hd) hd)
  have eq : block s g' h'-block s g h = block s (g'-g) h + block s g (h'-h) +
      block s (g'-g) (h'-h) := by simp only [block,map_sub]; ring
  intro i
  rw [eq,coeff_add,coeff_add]
  refine (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl |>.trans ?_)
  exact (add_le_add (add_le_add (block_cap hs dg eg hh i) (block_cap hs hd hg eh i))
    (block_cap hs dg eg eh i)).trans_eq (by ring)

def cost (r G H τ : ℝ) (z : ℂ) :=
  r + ‖z-1‖*(4*G*H) + ‖z‖*(4*G*H)*(2*τ+τ^2)

/-- Theorem 6.2, equation (6.2). Use the leading-coefficient ratio
for `z` and a positive lower bound on both sets of mean masses for `D`.
This result applies before rounding the lifted roots. -/
theorem transfer {g' h' : ℂ[X]} (z : ℂ) {r D : ℝ} (hs : 0 < s) (hd : g.natDegree < 2*s)
    (dg : g'.natDegree ≤ g.natDegree) (dh : h'.natDegree ≤ h.natDegree)
    (hg : ∀ i, peak (g.coeff i) ≤ G) (hh : ∀ i, peak (h.coeff i) ≤ H)
    (ht : 0 ≤ τ)
    (eg : ∀ i ≤ g.natDegree, ‖(g'-g).coeff i‖ ≤ τ*envelope g.natDegree g i)
    (eh : ∀ i ≤ h.natDegree, ‖(h'-h).coeff i‖ ≤ τ*envelope h.natDegree h i)
    (res : ∀ i ≤ n, ‖(block s g h-p).coeff i‖ ≤ r) (pos : 0 < D)
    (pre : ∀ m ≤ n+1, (m:ℝ)*D ≤ ∑ i ∈ range m, ‖p.coeff i‖)
    (post : ∀ m ≤ n+1, (m:ℝ)*D ≤ ∑ i ∈ range m, ‖p.coeff (n-i)‖) :
    Stable n p (C z * block s g' h') (cost r G H τ z / D) := by
  have a := Cap.of_peak hg
  have b := Cap.of_peak hh
  have size := block_cap hs hd a b
  have err := difference hs hd dg a b (a.tropical ht dg eg) (b.tropical ht dh eh)
  have eq : 2*(Real.sqrt 2*G)*(Real.sqrt 2*H) = 4*G*H := by
    linear_combination 2*G*H * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [eq] at size err
  have hr := (norm_nonneg _).trans (res 0 (Nat.zero_le _))
  have hm := size.nonneg
  have nn : 0 ≤ cost r G H τ z := by unfold cost; positivity
  have cap (i) (hi : i ≤ n) : ‖(C z * block s g' h'-p).coeff i‖ ≤ cost r G H τ z / D * D := by
    rw [div_mul_cancel₀ _ pos.ne']
    have id : C z * block s g' h'-p = (block s g h-p) + C (z-1)*block s g h +
        C z*(block s g' h'-block s g h) := by rw [map_sub,map_one]; ring
    rw [id,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul]
    refine (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl |>.trans ?_)
    rw [norm_mul,norm_mul]
    exact (add_le_add (add_le_add (res _ hi)
      (mul_le_mul_of_nonneg_left (size i) (norm_nonneg _)))
      (mul_le_mul_of_nonneg_left (err i) (norm_nonneg _))).trans_eq (by unfold cost; ring)
  simpa using density (K:=1) pos.le (div_nonneg nn pos.le) cap
    (fun m h => by simpa using pre m h) (fun m h => by simpa using post m h)

end CertifiedRoots.AllRoots.Overlap
