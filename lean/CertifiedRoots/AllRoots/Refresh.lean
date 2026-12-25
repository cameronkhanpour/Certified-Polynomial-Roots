import CertifiedRoots.AllRoots.Tail

/-! Full ancestors are independent of shortened rows. Each refresh
uses the last full ancestor and resets the history of deleted terms. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Grid
open Polynomial Finset DyadicRecovery DyadicRecovery.Screen DyadicRecovery.Plan Traversal

variable {a : Input} {g n j u f : ℕ} {V : ℂ[X]} {c x : ℂ} {sel : Bool} {r : Row}

structure Chart (a : Input) (g : ℕ) (V : ℂ[X]) : Prop where
  degree : V.natDegree ≤ a.degree g
  mass : DyadicRecovery.mass (a.degree g) 1 V ≤ 2^a.C g

def fresh (a : Input) (g n : ℕ) (w : ℂ[X]) : Row :=
  ⟨floorRow w (Work.len a g n-1), Work.len a g n-1, (n+1)*localUnit a g⟩

structure Full (a : Input) (g : ℕ) (sel : Bool) (V : ℂ[X]) (n : ℕ) (c : ℂ) (r : Row) :
    Prop where
  chart : Chart a g V
  center : components c ≤ 2
  shape : r.deg = Work.len a g n-1
  stored : r.poly.natDegree ≤ r.deg
  grid : OnGrid r.poly
  error : r.err = (n+1)*localUnit a g
  close : dist sel (a.degree g) r.poly (target V (fullBits a g) n c) ≤ r.err

theorem Full.valid (H : Full a g sel V n c r) (u f : ℕ) :
    r.Valid sel (target V (fullBits a g) n c) (a.degree g) (localUnit a g)
      n (Work.len a g n) u f := by
  obtain ⟨lo,hi⟩ := len_bounds a g n
  have he : localUnit a g ≤ r.err := by
    rw [H.error]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  exact ⟨target_degree H.chart.degree ..,H.stored,by rw [H.shape]; omega,hi,H.grid,
    (room a g).pos.trans he,((room a g).floors hi).trans (Nat.cast_le.mpr he),
    H.close, History.start H.error.le⟩

def root (a : Input) (g : ℕ) (V : ℂ[X]) := fresh a g 0 (target V (fullBits a g) 0 0)

theorem initial (H : Chart a g V) (sel : Bool) : Full a g sel V 0 0 (root a g V) := by
  have hz : components 0 ≤ 2 := by norm_num [components]
  refine ⟨H,hz,rfl,Graeffe.model_degree ..,floor_grid _ _,rfl,?_⟩
  have h := dist_floor sel (target V (fullBits a g) 0 0) (room a g)
    (planned_tail H.degree H.mass hz 0)
  have same (d : ℕ) (P : ℂ[X]) : dist sel d P P = 0 := by
    simp [dist,DyadicRecovery.Shift.mass,components]
  rw [same,zero_add] at h
  simpa only [root,fresh,zero_add,one_mul] using h

def refresh (a : Input) (g n : ℕ) (r : Row) (x : ℂ) (j : ℕ) :=
  fresh a g (n+j) (shifted r.poly x (side j))

theorem Full.refresh (H : Full a g sel V n c r)
    (hj : 0 < j) (hx : components x ≤ (1-side j)/64)
    (hc : components (c + (↑(128*side n : ℝ):ℂ)*x) ≤ 2) :
    Full a g sel V (n+j) (c + (↑(128*side n : ℝ):ℂ)*x)
      (Grid.refresh a g n r x j) := by
  refine ⟨H.chart,hc,rfl,Graeffe.model_degree ..,floor_grid _ _,rfl,?_⟩
  have hw : r.poly.natDegree ≤ a.degree g := H.stored.trans (by
    rw [H.shape]; have := len_bounds a g n; omega)
  have move := dist_move sel (target_degree H.chart.degree (fullBits a g) n c) hw hj hx
  rw [target_shift] at move
  refine (dist_floor sel _ (room a g) (planned_tail H.chart.degree H.chart.mass hc (n+j))).trans
    ((add_le_add (move.trans H.close) le_rfl).trans ?_)
  simp only [Grid.refresh,fresh,H.error,←Nat.cast_add]
  apply Nat.cast_le.mpr
  rw [←Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (by omega)

/-- The small-mass threshold, in units of the full grid. -/
def threshold (a : Input) (g : ℕ) : ℕ := 2^(fullBits a g-a.G g)

lemma threshold_eq (a : Input) (g : ℕ) :
    (threshold a g:ℝ) * 2^a.G g = 2^fullBits a g := by
  simp only [threshold,Nat.cast_pow,Nat.cast_ofNat,←pow_add,
    Nat.sub_add_cancel (show a.G g ≤ fullBits a g by unfold fullBits; omega)]

lemma budget_le (hn : n ≤ extent a g) (f : ℕ) :
    budget (a.degree g) (localUnit a g) n f ≤ (threshold a g:ℝ)/2^(20*a.degree g+200) := by
  have big : (n+1)*localUnit a g * 2^(a.degree g-f) * 2^(20*a.degree g+200) * 2^a.G g ≤
      2^fullBits a g := by
    refine le_trans ?_ (precision_covers a g)
    rw [mul_assoc _ (2^(20*a.degree g+200)),←pow_add,show 20*a.degree g+200+a.G g = a.G g+20*a.degree g+200 by omega]
    have h : n+1 ≤ 4*(extent a g+1)^2 := by nlinarith
    unfold localUnit
    gcongr
    exact Nat.sub_le ..
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^a.G g by positivity)
  rw [threshold_eq]
  unfold budget
  exact_mod_cast big

end CertifiedRoots.AllRoots.Grid
