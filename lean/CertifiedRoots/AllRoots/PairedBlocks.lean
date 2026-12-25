import CertifiedRoots.AllRoots.PairedLift
import CertifiedRoots.AllRoots.WorstCase

/-! Dense disjoint blocks. The low factor can fill every slot. The
rounded lift of the high factor can spill into gaps, so it is charged
separately, with extra bits. -/

noncomputable section
namespace CertifiedRoots.AllRoots.PairedLift
open Finset Polynomial DyadicRecovery.Rows

variable {s r d n : ℕ} {p f g F G H : ℂ[X]} {ε δ : ℝ}

private lemma from_peak (he : 0 ≤ ε)
    (h : ∀ R, 0 < R → ∃ j ≤ n, ∀ i ≤ n, wt R (g-p) i ≤ ε * wt R p j) :
    Stable n p g (((n:ℝ)+1)*ε) := by
  intro R hr t ht
  obtain ⟨j,hj,b⟩ := h R hr
  apply enough
  intro a ha
  rcases a.eq_empty_or_nonempty with rfl|ha'
  · simp only [sum_empty, card_empty, Nat.cast_zero, zero_mul, zero_add]
    exact sum_nonneg fun _ _ => le_max_right ..
  have k := pay (n:=n) (s:={j}) (x:=fun i => ((n:ℝ)+1)*ε*wt R p i)
    (singleton_subset_iff.mpr (mem_range.mpr (by omega))) t
  rw [sum_singleton,card_singleton,Nat.cast_one,one_mul] at k
  refine (sum_le_card_nsmul _ _ _ (fun i hi => b i
    (Nat.le_of_lt_succ (mem_range.mp (ha hi))))).trans ?_
  rw [nsmul_eq_mul]
  have size : (a.card:ℝ) ≤ n+1 := by
    exact_mod_cast (card_le_card ha).trans_eq (card_range _)
  refine (mul_le_mul_of_nonneg_right size (mul_nonneg he (pos hr p j))).trans ?_
  rw [← mul_assoc]
  exact k.trans (add_le_add (le_mul_of_one_le_left ht
    (by exact_mod_cast card_pos.mpr ha')) le_rfl)

/-- A deliberately conservative bound for the last multiplication.
Only the reference product is required to have disjoint blocks. -/
theorem spill (hr : r < s) (hf : f.natDegree ≤ r)
    (hg : g.natDegree ≤ d) (hh : H.natDegree ≤ s*d)
    (he : 0 ≤ ε) (h : Stable (s*d) (expand ℂ s g) H ε) :
    Stable (s*d+r) (expand ℂ s g*f) (H*f)
      (((↑(s*d+r):ℝ)+1) * (((↑(s*d+r):ℝ)+1)*ε)) := by
  have hs : 0 < s := by omega
  apply from_peak (by positivity)
  intro R hR
  obtain ⟨a,ha,ma⟩ := exists_max_image (range (d+1)) (wt (R^s) g)
    ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨b,hb,mb⟩ := exists_max_image (range (r+1)) (wt R f)
    ⟨0,mem_range.mpr (by omega)⟩
  have ad := Nat.le_of_lt_succ (mem_range.mp ha)
  have br := Nat.le_of_lt_succ (mem_range.mp hb)
  refine ⟨s*a+b,Nat.add_le_add (Nat.mul_le_mul_left _ ad) br,?_⟩
  have gf : wt R (expand ℂ s g*f) (s*a+b) = wt (R^s) g a * wt R f b := by
    rw [wt,DyadicRecovery.LiftBlocks.one_slot hs (hf.trans_lt hr) _ _ _ (br.trans_lt hr),
        wt, wt,norm_mul,pow_add,pow_mul]
    ring
  have ag := pos (pow_pos hR s) g a
  have bf := pos hR f b
  have m (i : ℕ) (_hi : i ≤ s*d) : wt R (expand ℂ s g) i ≤ wt (R^s) g a := by
    by_cases e : s ∣ i
    · obtain ⟨j,rfl⟩ := e
      have hj := Nat.le_of_mul_le_mul_left _hi hs
      rw [wt,coeff_expand_mul' hs,pow_mul]
      exact ma _ (mem_range.mpr (Nat.lt_succ_of_le hj))
    · simpa [wt,coeff_expand hs,e] using ag
  have left (i : ℕ) : wt R (H-expand ℂ s g) i ≤ ε * wt (R^s) g a := by
    by_cases e : i ≤ s*d
    · exact h.envelope he hR ag m i e
    have deg : (expand ℂ s g).natDegree ≤ s*d := by
      rw [natDegree_expand,Nat.mul_comm]; exact Nat.mul_le_mul_left _ hg
    have lo := (natDegree_sub_le (p:=H) (q:=expand ℂ s g)).trans (max_le hh deg)
    rw [wt,coeff_eq_zero_of_natDegree_lt (lo.trans_lt (not_le.mp e)),norm_zero,zero_mul]
    exact mul_nonneg he ag
  have right (j : ℕ) : wt R f j ≤ wt R f b := by
    by_cases e : j ≤ r
    · exact mb _ (mem_range.mpr (Nat.lt_succ_of_le e))
    rw [wt,coeff_eq_zero_of_natDegree_lt (hf.trans_lt (not_le.mp e)),norm_zero,zero_mul]
    exact bf
  intro i hi
  rw [gf,← sub_mul,wt,coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k => (H-expand ℂ s g).coeff j * f.coeff k)]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le ..) (pow_nonneg hR.le i)).trans ?_
  rw [sum_mul]
  have each (j : ℕ) (hj : j ∈ range (i+1)) :
      ‖(H-expand ℂ s g).coeff j * f.coeff (i-j)‖ * R^i ≤
        ε * wt (R^s) g a * wt R f b := by
    have e := mul_le_mul (left j) (right (i-j)) (pos hR f _) (mul_nonneg he ag)
    have u : R^i = R^j * R^(i-j) := by
      rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
    rw [norm_mul,u]
    unfold wt at *
    convert e using 1
    ring
  refine (sum_le_card_nsmul _ _ _ each).trans ?_
  rw [card_range,nsmul_eq_mul]
  have sz : ((i+1:ℕ):ℝ) ≤ (↑(s*d+r):ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hi
  exact (mul_le_mul_of_nonneg_right sz
    (mul_nonneg (mul_nonneg he ag) bf)).trans_eq (by ring)

def core (hp : p ≠ 0) (row : BinaryRow p) (he : 0 < ε) (hu : ε < 1) :=
  AllRoots.run hp row (show 0 < ε/8 by positivity) (by linarith) []

lemma core_spec (hp : p ≠ 0) (row : BinaryRow p) (he : 0 < ε) (hu : ε < 1) :
    let ys := core hp row he hu
    (∀ z ∈ ys, Dyadic z) ∧ Correct p.natDegree p (ε/8) ys ∧
      (product p.leadingCoeff ys).natDegree = p.natDegree := by
  have h := recovery_correct hp row (show 0 < ε/8 by positivity) (by linarith)
  exact ⟨h.1,h.2.1,h.2.2.1⟩

def allowance (n : ℕ) (ε : ℝ) := ε / ((n:ℝ)+1)^2

/-- High core first, then low core. The counter records generated pairs. -/
def blocks (k : ℕ) (hf : f ≠ 0) (rf : BinaryRow f) (hg : g ≠ 0) (rg : BinaryRow g)
    (he : 0 < ε) (hu : ε < 1) :=
  let n := 2^k*g.natDegree + f.natDegree
  let lifted := grow k (allowance n ε) (core hg rg he hu)
  (lifted.1 ++ core hf rf he hu, lifted.2)

private lemma join (z a b : ℂ) (ys xs : List ℂ) :
    product (z*(a*b)) (ys ++ xs) = C z * (product a ys * product b xs) := by
  simp only [product,List.map_append,List.prod_append,map_mul]
  ring

private lemma combine (he : 0 < ε) (hu : ε < 1) :
    (1+ε/8)*(1+ε/8)*(1+ε/8)-1 ≤ ε/2 := by
  nlinarith [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hu.le)]

/-- Full guarantee on the disjoint-block model. These hypotheses are
only about the input factors and the tolerance. -/
theorem blocks_correct (k : ℕ) (z : ℂ) (hf : f ≠ 0) (rf : BinaryRow f)
    (hg : g ≠ 0) (rg : BinaryRow g) (he : 0 < ε) (hu : ε < 1)
    (hr : f.natDegree < 2^k) :
    let ans := blocks k hf rf hg rg he hu
    let n := 2^k*g.natDegree + f.natDegree
    let P := C z * (expand ℂ (2^k) g * f)
    (∀ w ∈ ans.1, Dyadic w) ∧ Correct n P (ε/2) ans.1 ∧
      ans.2 + g.natDegree = 2^k * g.natDegree := by
  let n := 2^k*g.natDegree + f.natDegree
  let xs := core hf rf he hu
  let ys := core hg rg he hu
  let v := allowance n ε
  let zs := (grow k v ys).1
  let F := product f.leadingCoeff xs
  let G := product g.leadingCoeff ys
  obtain ⟨ex,ox,dx⟩ := core_spec hf rf he hu
  obtain ⟨ey,oy,dy⟩ := core_spec hg rg he hu
  have lenY : ys.length = g.natDegree := oy.length
  have lenZ : zs.length = 2^k * g.natDegree := (length_grow k v ys).trans (by rw [lenY])
  have vp : 0 < v := by unfold v allowance; positivity
  have vu : v ≤ 1 := by
    unfold v allowance
    exact (div_le_self he.le (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])).trans hu.le
  have sa : Stable f.natDegree f F (ε/8) := ox.uniform
  have sb : Stable g.natDegree g G (ε/8) := oy.uniform
  have base := sa.tensor sb (by positivity) (by positivity) hr le_rfl dx.le le_rfl dy.le
  have emitted := all_scales k ys vp vu (leadingCoeff_ne_zero.mpr hg)
  rw [lenY] at emitted
  have dh := ((product_spec (leadingCoeff_ne_zero.mpr hg) zs).2.1.trans lenZ).le
  have charge := spill hr dx.le dy.le dh (by positivity) emitted
  have rate : ((n:ℝ)+1)*(((n:ℝ)+1)*(v/8)) = ε/8 := by
    unfold v allowance
    field_simp
  rw [rate] at charge
  have both := (base.chain charge (by nlinarith) (by positivity)).scale z
  have leader : (C z * (expand ℂ (2^k) g * f)).coeff n =
      z*(g.leadingCoeff*f.leadingCoeff) := by
    rw [coeff_C_mul,DyadicRecovery.LiftBlocks.one_slot (by positivity) hr _ _ _ hr,
      coeff_natDegree,coeff_natDegree]
  refine ⟨List.forall_mem_append.mpr ⟨dyadic k v ys ey,ex⟩, correct ?_ (by positivity) ?_, ?_⟩
  · exact (List.length_append (as:=zs) (bs:=xs)).trans (congrArg₂ (·+·) lenZ ox.length)
  · rw [leader]
    change Stable n _ (product _ (zs ++ xs)) _
    rw [join]
    exact both.relax (by linarith [combine he hu])
  · have e := (work k v ys).trans (length_grow k v ys)
    rw [lenY] at e
    exact e

/-- The coefficients can be perturbed before a split. The scan concerns
the explicit model, never a product tree over the output points. -/
theorem transfer {a : ℂ[X]} {zs : List ℂ} {u : ℝ} {x b : ℕ → ℕ} {B : ℕ}
    (he : 0 < ε) (hu : ε < 1) (hv : 0 < u) (hB : 0 < B)
    (leader : a.coeff n = p.coeff n) (model : Correct n a (ε/2) zs)
    (lo : ∀ i ≤ n, u * x i ≤ ε/4 * ‖p.coeff i‖)
    (hi : ∀ i ≤ n, ‖(a-p).coeff i‖ ≤ u * b i)
    (ok : (MassScan.check n B x b).1 = true) : Correct n p ε zs := by
  have ap := MassScan.sound hv hB lo hi ok
  apply correct model.length he
  rw [← leader]
  exact (ap.chain model.uniform (by positivity) (by positivity)).relax (by nlinarith)

end CertifiedRoots.AllRoots.PairedLift
