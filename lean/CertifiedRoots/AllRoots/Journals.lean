import CertifiedRoots.AllRoots.Subdivision

/-! Generate complete selection journals, before choosing either shift.
The number of raw marks is charged to visits, including duplicates
between cells. Only the final scan needs valid grid indices. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Traversal
open Finset Polynomial DyadicRecovery DyadicRecovery.Trace DyadicRecovery.Screen DyadicRecovery.Endpoint
open scoped Classical

def domain := {x : ℂ | ‖x‖ ≤ 1}

variable {d u E D H B : ℕ} {V : ℂ[X]}

theorem select (hp : V.natDegree ≤ d) (hm : DyadicRecovery.mass d 1 V ≤ 2^H)
    (depth : E + H + d.size + 12 ≤ D) (hu : d ≤ 16*u) (hb : E+d.size+7 ≤ B) (i : ℤ) :
    Selector domain V u (side E) i (↑(blocked V d E B D)) 0 1 := by
  suffices ∀ left k : ℕ, k + left = D → ∀ j ∈ cells (splitSlope V d E B) k,
      Selector domain V u (side E) i (↑(blocked V d E B D)) (center k j) (side k) by
    simpa [side] using this D 0 (by omega) (0,0) (by simp [cells])
  intro left
  induction left using Nat.strong_induction_on with
  | ind left ih =>
    intro k hk j hj
    let P := localPoly V k j
    have deg : P.natDegree ≤ d := shifted_degree hp _ _
    have hrow := score_row deg B
    have paid : (↑(d+1:ℕ):ℝ)*(1/2^B) ≤ side E/128 := by
      rw [side]
      field_simp
      have step : (↑(d+1:ℕ):ℝ) ≤ 2^d.size := by exact_mod_cast Nat.lt_size_self d
      have pow : (2:ℝ)^(E+d.size+7) ≤ 2^B := pow_le_pow_right₀ (by norm_num) hb
      rw [pow_add,pow_add] at pow
      nlinarith [mul_le_mul_of_nonneg_right step (show 0 ≤ (2:ℝ)^E by positivity)]
    have bound : (↑(d+1:ℕ):ℝ)*(1/2^B)+0 ≤
        (DyadicRecovery.mass d (1/64) (derivative P) + side E)/128 := by
      linarith [mass_nonneg d (by norm_num : (0:ℝ) ≤ 1/64) (derivative P)]
    have finish (h : Decision P (derivative P).coeff (P.coeff 0) (score P d B) 0 ((↑(d+1:ℕ):ℝ)*(1/2^B))
        (side E) (i*side E) (i*side E) u (blocked V d E B D)) :
        Selector domain V u (side E) i (blocked V d E B D) (center k j) (side k) :=
      leaf domain rfl (Nat.le_succ_of_le deg) hu (side_pos k) (side_le k) hrow
        (by simp [P,localPoly]) bound (by positivity) (side_pos E) ⟨le_rfl,le_rfl⟩ h
    by_cases tiny : score P d B ≤ 2*side E
    · apply finish
      refine .block (P.coeff 0).re tiny (by simp; exact div_nonneg (side_pos E).le (by norm_num)) ?_
      intro t hlo hhi
      refine mem_biUnion.mpr ⟨k,mem_range.mpr (by omega),mem_biUnion.mpr ⟨j,hj,?_⟩⟩
      change t ∈ marks P d E B
      simpa [marks,tiny] using And.intro hlo hhi
    by_cases empty : clear (derivative P) d
    · exact finish (.wide (lt_of_not_ge tiny) (clear_inner (derivative_degree deg) empty))
    have splitHere : splitSlope V d E B k j := ⟨lt_of_not_ge tiny,empty⟩
    by_cases last : left = 0
    · apply Selector.endCell
      intro x hx hsq
      have hc : ‖center k j‖ ≤ 1+128*side k := by
        have t := close hsq (s:=4*side k) le_rfl
        have a := norm_sub_norm_le (center k j) x
        rw [norm_sub_rev] at a
        change ‖x‖ ≤ 1 at hx
        linarith [side_pos k]
      have hs := small_ending hp hc (E:=E) (C₀:=H) (D:=k) (by omega)
        (by unfold side; ring) hm hrow (by positivity)
      exact (tiny hs).elim
    apply Selector.branch
    intro x y
    rw [← next_center,← side_next]
    exact ih (left-1) (by omega) _ (by omega) _ (descend hj splitHere x y)

variable {a : Plan.Input} {g : ℕ}

def journal (a : Plan.Input) (g E : ℕ) (hv : a.Valid g)
    (V : Fin (a.charts g) → ℂ[X]) (deg : ∀ c, (V c).natDegree ≤ a.degree g) :
    Journal a g :=
  let f := fun c => splitSlope (V c) (a.degree g) E (fullBits a g)
  let raw := univ.biUnion fun c => blocked (V c) (a.degree g) E (fullBits a g) (a.D g)
  {
    records := (raw.image (fun t => ((2:ℤ)^g-t).toNat)).toList
    depth := a.D g
    limit := by have := hv.selector; omega
    visits := fun c k => (cells (f c) k).card
    initial := by intro c; simp [cells]
    split := fun c k _ => ⟨_,slope_level (a.degree_bound g).1 (deg c) E (fullBits a g) k,
      children_count (f c) k⟩
    count := by
      rw [length_toList,mul_sum]
      exact card_image_le.trans (card_biUnion_le.trans
        (sum_le_sum fun c _ => blocked_card ..))
  }

theorem recorded (E : ℕ) (hv : a.Valid g) (V : Fin (a.charts g) → ℂ[X])
    (deg : ∀ c, (V c).natDegree ≤ a.degree g) (c : Fin (a.charts g)) (t : ℤ)
    (ht : valid g t) (hm : t ∈ blocked (V c) (a.degree g) E (fullBits a g) (a.D g)) :
    t ∈ (journal a g E hv V deg).used := by
  unfold Journal.used journal
  simp only [toList_toFinset]
  refine mem_image.mpr ⟨_,mem_image.mpr ⟨t,mem_biUnion.mpr ⟨c,mem_univ _,hm⟩,rfl⟩,?_⟩
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr ht.2),sub_sub_cancel]

end CertifiedRoots.AllRoots.Traversal
