import CertifiedRoots.AllRoots.Schedule
import CertifiedRoots.DyadicRecovery.RingModel

/-! Linking the rounded tail recurrence to both tests for a short
Taylor model. A successful cut at order j removes all orders ≥ j,
except that the linear term is always retained. -/
namespace CertifiedRoots.AllRoots.Traversal
open Finset DyadicRecovery DyadicRecovery.Plan
variable {a : Input} {g σ K S : ℕ}

lemma trim_safe {cap A left j : ℕ} (hcap : cap ≤ K) (len : j+left = cap) :
    trim K σ cap left (j+1) (Ring.raised K σ A j) = cap ∨
    ∃ m ≤ trim K σ cap left (j+1) (Ring.raised K σ A j),
      Ring.raised K σ A (m+1) ≤ 1 ∧ 2*(2*(K-m)) ≤ 3*σ*(m+1) := by
  induction left generalizing j with
  | zero => exact Or.inl rfl
  | succ l ih =>
    rw [trim]
    simp only [show K-(j+1)+1 = K-j by omega]
    split
    · rename_i h
      exact Or.inr ⟨j,by omega,by rw [Ring.raised]; exact h.1,h.2⟩
    · simpa only [Ring.raised] using ih (j:=j+1) (by omega)

def orderCap (a : Input) (g K S : ℕ) :=
  min (min (a.degree g) K) ((6*(a.G g+a.τ+a.n.size+2*S+12)+6)/7)

def orders (a : Input) (g K σ S : ℕ) :=
  let cap := orderCap a g K S
  trim K σ cap cap 1 (2^(a.G g+a.τ+a.n.size+14))

theorem order_bound (a : Input) (g K σ S : ℕ) :
    orders a g K σ S ≤ a.degree g ∧ orders a g K σ S ≤ K := by
  have h : orders a g K σ S ≤ orderCap a g K S :=
    (trim_cut le_rfl (Nat.add_comm 1 _) _).1
  unfold orderCap at h; omega

theorem order_safe (hv : a.Valid g) (hd : a.degree g ≠ a.n) (hS : S ≤ a.span) (K σ : ℕ) :
    Ring.Enough K σ (orders a g K σ S) (a.G g) (a.τ+a.n.size) S := by
  let cap := orderCap a g K S
  let A := a.G g+14+(a.τ+a.n.size)
  have h := trim_safe (K:=K) (σ:=σ) (A:=A) (cap:=cap) (j:=0) (left:=cap)
    (by unfold cap orderCap; omega) (by omega)
  have base : Ring.raised K σ A 0 = 2^(a.G g+a.τ+a.n.size+14) := by
    rw [Ring.raised,show A = a.G g+a.τ+a.n.size+14 by unfold A; omega]
  rw [base] at h
  rcases h with eq|short
  · change orders a g K σ S = cap at eq
    rw [eq]
    have := hv.truncation.resolve_left hd
    unfold Ring.Enough cap orderCap
    by_cases cut : min (min (a.degree g) K) ((6*(a.G g+a.τ+a.n.size+2*S+12)+6)/7) = K
    · exact Or.inl cut
    · right; left; omega
  · exact Or.inr (Or.inr short)

def frequencies (a : Input) (g σ : ℕ) := min a.n (σ*(a.G g+a.τ+a.n.size+14))

/-- At full span this includes the same cap and every update of the
tail used by the boundary work lower bound. -/
lemma boundary_orders (a : Input) (g : ℕ) :
    let σ := boundary a.n a.L
    orders a g a.n σ ((a.n+σ-1)/σ) = boundaryDegree a g := by
  simp [orders,orderCap,min_eq_left (a.degree_bound g).2,boundaryDegree]

noncomputable section
open scoped Classical

def limit (a : Input) (g σ : ℕ) (r : ℝ) :=
  if r+3/(2*σ) ≤ 1 then frequencies a g σ else a.n

def growth (a : Input) (σ : ℕ) (r : ℝ) :=
  if r+3/(2*σ) ≤ 1 then 0 else (a.n+σ-1)/σ

lemma limit_le (a : Input) (g σ : ℕ) (r : ℝ) : limit a g σ r ≤ a.n := by
  unfold limit frequencies; split <;> omega

lemma limit_spec (a : Input) (g σ : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    limit a g σ r = a.n ∨ ((a.G g+(a.τ+a.n.size)+14)*σ ≤ limit a g σ r ∧
      ‖(r:ℂ)‖ + 2/(3*(σ:ℝ)) ≤ 1-5/(6*(σ:ℝ))) := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
  unfold limit frequencies
  split
  · rename_i h
    rw [mul_comm,← Nat.add_assoc (a.G g)]
    rcases le_total a.n ((a.G g+a.τ+a.n.size+14)*σ) with le|le
    · exact Or.inl (min_eq_left le)
    · right
      exact ⟨(min_eq_right le).ge,by
        rw [le_sub_iff_add_le,add_assoc,show (2:ℝ)/(3*σ) + 5/(6*σ) = 3/(2*σ) by ring]; exact h⟩
  · exact Or.inl rfl

lemma growth_le {r : ℝ} (hs : 0 < σ) (reg : r+3/(2*σ) ≤ 1 ∨ a.n ≤ σ*a.span) :
    growth a σ r ≤ a.span := by
  unfold growth; split
  · omega
  next h =>
    have := reg.resolve_left h
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hs).mpr
      (by rw [Nat.succ_mul,mul_comm a.span]; omega))

lemma growth_ge {r : ℝ} (hs : 0 < σ) (reg : ¬r+3/(2*σ) ≤ 1) :
    a.n ≤ σ*growth a σ r := by
  rw [growth,ite_eq_right_iff.mpr (fun h => (reg h).elim),mul_comm]
  exact Ring.up hs

def zeroHigh (d : ℕ) (v : ℕ → ℂ) (j : ℕ) : ℂ := if j ≤ d then v j else 0

lemma model_zeroHigh {d D : ℕ} (h : d ≤ D) (v : ℕ → ℂ) :
    model (zeroHigh d v) D = model v d := by
  rw [model,model,← Finset.sum_subset (range_mono (Nat.succ_le_succ h))]
  · exact sum_congr rfl fun i hi => by simp [zeroHigh,Nat.le_of_lt_succ (mem_range.mp hi)]
  intro i _ hi
  rw [mem_range] at hi
  simp [zeroHigh,show ¬i ≤ d by omega]

end
end CertifiedRoots.AllRoots.Traversal
