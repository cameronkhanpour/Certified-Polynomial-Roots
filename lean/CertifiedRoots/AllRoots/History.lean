import CertifiedRoots.AllRoots.Links

/-! Error accounting for a path within one anchor block. Every strict
shortening inserts one new degree. The certificate for that degree
covers all remaining descendants and all remaining amplifications. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Grid
open Polynomial Finset DyadicRecovery.Shift DyadicRecovery.ClearDisk Work

variable {d l t m u f E k h : ℕ} {p w : ℂ[X]} {v : Sample}

def budget (d l t f : ℕ) : ℝ := ((t:ℝ)+1)*l*2^(d-f)

def History (d l t m u f E : ℕ) (p : ℂ[X]) : Prop :=
  ∃ (s : Finset ℕ) (loss : ℕ → ℝ),
    (∀ r ∈ s, m ≤ r) ∧
    (∀ r ∈ s, ∀ j ≤ u, ∀ z : ℂ[X], z.natDegree ≤ d → Link p z j →
      ∀ b ≤ f, Term z d r (loss r * 2^b)) ∧
    (E:ℝ) ≤ budget d l t f + ∑ i ∈ s, loss i

lemma History.start (he : E ≤ (t+1)*l) : History d l t m u f E p := by
  refine ⟨∅,fun _ => 0,by simp,by simp,?_⟩
  rw [sum_empty,add_zero]
  exact (show (E:ℝ) ≤ ((t:ℝ)+1)*l by exact_mod_cast he).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))

lemma History.current (H : History d l t m u f E p) (hp : p.natDegree ≤ d) :
    ∃ (s : Finset ℕ) (loss : ℕ → ℝ), (∀ i ∈ s, m ≤ i) ∧
    (∀ i ∈ s, Term p d i (loss i)) ∧ (E:ℝ) ≤ budget d l t f + ∑ i ∈ s, loss i := by
  obtain ⟨s,g,low,terms,he⟩ := H
  exact ⟨s,g,low,fun i hi => by
    simpa using terms i hi 0 (Nat.zero_le _) p hp (.refl _) 0 (Nat.zero_le _),he⟩

lemma History.bound (H : History d l t m u f E p) (hp : p.natDegree ≤ d) :
    (E:ℝ) ≤ budget d l t f + circle d (1/64) p.coeff / 2^decay m := by
  obtain ⟨s,g,low,terms,he⟩ := H.current hp
  exact (protected_block s g low terms he).1

lemma History.relax {b : ℕ} (H : History d l t m u f E p) (hb : b ≤ f) :
    History d l t m u b E p := by
  obtain ⟨s,g,low,terms,he⟩ := H
  refine ⟨s,g,low,fun i hi j hj z hz hz' a ha =>
    terms i hi j hj z hz hz' a (ha.trans hb),he.trans (add_le_add ?_ le_rfl)⟩
  unfold budget
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

lemma History.child (H : History d l t m (u+1) f E p) (link : Link p w 1) :
    History d l (t+1) m u f (E+l) w := by
  obtain ⟨s,g,low,terms,he⟩ := H
  refine ⟨s,g,low,?_,?_⟩
  · intro i hi j hj z hz step
    exact terms i hi (1+j) (by omega) z hz (link.trans step)
  · rw [Nat.cast_add]
    unfold budget at *
    push_cast
    linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) l)
      (one_le_pow₀ (n:=d-f) (by norm_num : (1:ℝ) ≤ 2))]

/-- The integer update including the extra unit after a right shift. -/
def charge (v : Sample) (d k : ℕ) :=
  (k+2)*v.E + v.S d / 2^(2*v.q-v.A d) + 1

lemma charge_le (pos : 1 ≤ v.E) (hk : k+2 < 2^h) (ha : v.A d ≤ 2*v.q) :
    (charge v d k:ℝ) ≤ (v.E:ℝ)*2^h + (v.S d:ℝ)*2^v.A d/2^(2*v.q) := by
  have h1 : (k+2)*v.E+1 ≤ v.E*2^h := by
    have h' := Nat.mul_le_mul_right v.E hk
    rw [Nat.succ_mul,mul_comm (2^h)] at h'
    omega
  have h2 : ((v.S d/2^(2*v.q-v.A d):ℕ):ℝ) ≤ (v.S d:ℝ)*2^v.A d/2^(2*v.q) := by
    rw [show (2:ℝ)^(2*v.q) = 2^(2*v.q-v.A d)*2^v.A d by
      rw [←pow_add,Nat.sub_add_cancel ha],mul_div_mul_right _ _ (by positivity),
      le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (v.S d) (2^(2*v.q-v.A d))
  unfold charge
  rw [add_right_comm,Nat.cast_add]
  exact add_le_add (by exact_mod_cast h1) h2

lemma History.shorten (H : History d l t m u ((u+1)*h) v.E p)
    (hp : p.natDegree ≤ d) {a : ℕ → ℂ} (rec : v.records d a)
    (ap : Approx d k p.coeff a v.E) (pos : 1 ≤ v.E)
    (hk : k+2 < 2^h) (hh : 2 ≤ h) (span : u ≤ v.u)
    (hq : v.q = 32*(v.u+8)*(v.A d+4+h)) (cut : v.q < m) (width : m ≤ d)
    (floor : budget d l t ((u+1)*h) ≤ (v.S d:ℝ)/2^(20*d+200)) :
    History d l t v.q u (u*h) (charge v d k) p := by
  obtain ⟨small,le,_⟩ := probe_ready rec ap cut.le width floor (H.bound hp)
  have has : 0 < v.S d := pos.trans le
  have marg := DyadicRecovery.shortening_margins _ v.u h (v.positive d) hh
  dsimp only at marg
  rw [←hq] at marg
  have ha : v.A d ≤ 2*v.q := by omega
  have room : (u+1)*h ≤ d := by
    refine le_trans ?_ (cut.le.trans width)
    have step := Nat.mul_le_mul_right h (Nat.succ_le_succ span)
    have high := marg.2.2.1
    rw [mul_assoc] at high
    exact step.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 32)).trans high)
  obtain ⟨s,g,low,terms,he⟩ := H
  let next := fun i => if i = v.q then (v.S d:ℝ)*2^v.A d/2^(2*v.q) else g i*2^h
  have fresh : ∀ i ∈ s, i ≠ v.q := fun i hi => ne_of_gt (cut.trans_le (low i hi))
  refine ⟨insert v.q s,next,?_,?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact le_rfl
    · exact cut.le.trans (low i hi)
  · intro i hi j hj z hz hz' b hb
    rcases mem_insert.mp hi with rfl | hi
    · obtain ⟨x,y,hx,hy,hy',desc⟩ := hz'.desc hp
      simp only [next,ite_true,div_mul_eq_mul_div,mul_assoc,←pow_add]
      exact Sample.clearance rec ap has hk.le hh hq small hz desc hx hy hy'
        (hj.trans span) (hb.trans (Nat.mul_le_mul_right _ (by omega)))
    · simp only [next,ite_eq_right (fresh i hi),mul_assoc,←pow_add]
      exact terms i hi j hj z hz hz' (h+b) (by rw [Nat.succ_mul]; omega)
  · rw [sum_insert (fun h => fresh _ h rfl),
      show ∑ i ∈ s, next i = (∑ i ∈ s, g i)*2^h by
        rw [sum_mul]; exact sum_congr rfl fun i hi => ite_eq_right (fresh i hi)]
    have spread : budget d l t ((u+1)*h)*2^h = budget d l t (u*h) := by
      rw [Nat.succ_mul] at room ⊢
      unfold budget
      rw [mul_assoc _ (2^(_-_):ℝ),←pow_add,show d-(u*h+h)+h = d-u*h by omega]
    refine (charge_le pos hk ha).trans ?_
    have z := mul_le_mul_of_nonneg_right he (show 0 ≤ (2:ℝ)^h by positivity)
    rw [add_mul,spread] at z
    simp only [next,ite_true]
    linarith

end CertifiedRoots.AllRoots.Grid
