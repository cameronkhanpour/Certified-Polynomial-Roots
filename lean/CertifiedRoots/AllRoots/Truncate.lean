import CertifiedRoots.AllRoots.History
import CertifiedRoots.AllRoots.Rows

/-! The two projections use the same prefix of the original row.
The derivative projection loses its last entry. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Grid
open Finset Polynomial DyadicRecovery DyadicRecovery.Shift Work

variable {p w : ℂ[X]} {d k q : ℕ} {sel : Bool} {t : Sample}

/-- Preserve the unspent allowance for the constant during selection. -/
private lemma truncated {a v : ℕ → ℂ} {e : ℝ} (ap : Approx d k a v e)
    {keep : ℕ} (hq : q ≤ keep) :
    circle d 32 (fun j => (if j < keep then v j else 0)-a j) ≤
      circle d 32 (fun j => v j-a j) +
        circle d 32 (fun j => v j-shrink v e j) + circle d 128 (shrink v e)/4^q := by
  unfold circle DyadicRecovery.Shift.mass
  rw [sum_div,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have hw : 0 ≤ components (shrink v e j) := components_nonneg _
  have hh : 0 ≤ components (v j-shrink v e j) := components_nonneg _
  dsimp only
  split_ifs with hj
  · exact (le_add_of_nonneg_right (mul_nonneg hh (by positivity))).trans
      (le_add_of_nonneg_right (by positivity))
  have hu : components (0-a j) ≤ components (v j-a j) + components (v j) := by
    have hx := components_add (v j-a j) (-(v j))
    rw [show v j-a j + -(v j) = 0-a j by abel] at hx
    simpa [components] using hx
  have ht : components (shrink v e j)*32^j ≤ components (shrink v e j)*128^j/4^q := by
    rw [le_div_iff₀ (by positivity),mul_assoc,show (128:ℝ) = 32*4 by norm_num,mul_pow]
    have hq' : q ≤ j := by omega
    gcongr
    norm_num
  rw [(scaling ap.pos v j).2]
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ (32:ℝ)^j by positivity),ht]

theorem dist_prefix (hp : p.natDegree ≤ d) (hw : w.natDegree ≤ d)
    (ap : Approx d k (view sel p).coeff (view sel w).coeff t.E)
    (close : dist sel d w p ≤ t.E) (record : t.records d (view sel w).coeff)
    (pos : 0 < t.S d) (ha : t.A d ≤ 2*t.q) (hq : t.q ≤ d) :
    dist sel d (prefixRow w t.q) p ≤ charge t d k := by
  have hc : (prefixRow w t.q).natDegree ≤ d := (Graeffe.model_degree ..).trans hq
  rw [split_dist hp hc,coeff_prefix,ite_eq_left (Nat.zero_le _)]
  simp only [prefix_view]
  rw [split_dist hp hw] at close
  have tail := (div_le_div_of_nonneg_right (Sample.scored record pos)
    (by positivity : 0 ≤ (4:ℝ)^t.q)).trans (allow_unit _ _ _ ha)
  have cut := truncated ap (show t.q ≤ kept sel t.q by cases sel <;> simp [kept])
  have lost := ap.loss
  unfold charge
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  linarith only [tail,cut,close,lost]

structure Row where
  poly : ℂ[X]
  deg : ℕ
  err : ℕ

namespace Row
variable {l m u f n span : ℕ} {r : Row}

/-- The integer score is computed before taking the minimum.
The early return for a short input follows from the minimum score. -/
def sample (r : Row) (sel : Bool) (d k span : ℕ) : Sample :=
  let v : Sample := ⟨fun i => ⌊components ((view sel r.poly).coeff i)⌋₊, r.err, span, 0⟩
  { v with q := min r.deg (32*(span+8)*(v.A d+4+(k+2).size)) }

lemma sample_q (r : Row) (sel : Bool) (d k span : ℕ) :
    (r.sample sel d k span).q =
      min r.deg (32*(span+8)*((r.sample sel d k span).A d+4+(k+2).size)) := rfl

lemma sample_short (h : r.deg ≤ 32*(span+8)*(5+(k+2).size)) :
    (r.sample sel d k span).q = r.deg := by
  rw [sample_q]
  exact min_eq_left (h.trans (Nat.mul_le_mul_left _ (by
    have := (r.sample sel d k span).positive d
    omega)))

def probe (r : Row) (sel : Bool) (d k span : ℕ) : Row :=
  let v := r.sample sel d k span
  if v.q < r.deg then ⟨prefixRow r.poly v.q, v.q, charge v d k⟩ else r

structure Valid (r : Row) (sel : Bool) (p : ℂ[X]) (d l n k u f : ℕ) : Prop where
  degree : p.natDegree ≤ d
  stored : r.poly.natDegree ≤ r.deg
  width : r.deg < k
  length : k ≤ d+1
  grid : OnGrid r.poly
  positive : 1 ≤ r.err
  floors : ∑ i ∈ range k, (32:ℝ)^i ≤ r.err
  close : dist sel d r.poly p ≤ r.err
  history : History d l n r.deg u f r.err (view sel p)

lemma Valid.approx (H : r.Valid sel p d l n k u f) :
    Approx d k (view sel p).coeff (view sel r.poly).coeff r.err :=
  approximate H.degree H.stored H.width H.length H.close H.floors

lemma Valid.records (H : r.Valid sel p d l n k u f) (span : ℕ) :
    (r.sample sel d k span).records d (view sel r.poly).coeff := by
  intro i _
  obtain ⟨c,hc⟩ := H.grid.project sel i
  change (⌊components ((view sel r.poly).coeff i)⌋₊:ℝ) = _
  rw [hc,Nat.floor_natCast]

/-- Propagation through a real probe, including clipping to zero,
the degree cap and the floor-plus-one update for the error. -/
theorem Valid.probe (H : r.Valid sel p d l n k u ((u+1)*(k+2).size)) (hu : u ≤ span)
    (floor : budget d l n ((u+1)*(k+2).size) ≤
      ((r.sample sel d k span).S d:ℝ)/2^(20*d+200)) :
    (r.probe sel d k span).Valid sel p d l n k u (u*(k+2).size) := by
  let v := r.sample sel d k span
  have eq : v.q = min r.deg (32*(span+8)*(v.A d+4+(k+2).size)) := sample_q ..
  have he : v.E = r.err := rfl
  have hu' : u ≤ v.u := hu
  have hw := H.width
  have hw' := H.length
  have bound : r.deg ≤ d := by omega
  change (if v.q < r.deg then Row.mk (prefixRow r.poly v.q) v.q (charge v d k)
    else r).Valid _ _ _ _ _ _ _ _
  split
  case isFalse =>
    exact { H with history := H.history.relax (Nat.mul_le_mul_right _ (Nat.le_succ _)) }
  case isTrue cut =>
    have hq : v.q = 32*(v.u+8)*(v.A d+4+(k+2).size) := by
      change v.q = 32*(span+8)*(v.A d+4+(k+2).size)
      omega
    have hk : 2 ≤ (k+2).size := Nat.lt_size.mpr (by norm_num)
    have hm := DyadicRecovery.shortening_margins _ v.u _ (v.positive d) hk
    dsimp only at hm
    rw [←hq] at hm
    have test : v.A d ≤ 2*v.q := by omega
    have record : v.records d (view sel r.poly).coeff := H.records span
    have ap : Approx d k (view sel p).coeff (view sel r.poly).coeff v.E := H.approx
    have hi : History d l n r.deg u ((u+1)*(k+2).size) v.E (view sel p) := H.history
    have pos : 1 ≤ v.E := H.positive
    have hp := view_degree sel H.degree
    have S := (probe_ready record ap cut.le bound floor (hi.bound hp)).2.1
    have inc : r.err ≤ charge v d k := by
      unfold charge
      rw [he]
      exact (Nat.le_mul_of_pos_left _ (by omega : 0 < k+2)).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    exact ⟨H.degree,Graeffe.model_degree ..,cut.trans hw,hw',H.grid.prefix _,
      H.positive.trans inc,H.floors.trans (Nat.cast_le.mpr inc),
      dist_prefix H.degree (H.stored.trans bound) ap H.close record
        (pos.trans S) test (cut.le.trans bound),
      hi.shorten hp record ap pos (Nat.lt_size_self _) hk hu' hq cut bound floor⟩

end Row
end CertifiedRoots.AllRoots.Grid
