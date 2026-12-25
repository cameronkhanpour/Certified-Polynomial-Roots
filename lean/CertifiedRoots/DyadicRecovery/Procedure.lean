import CertifiedRoots.DyadicRecovery.Assembly
import CertifiedRoots.DyadicRecovery.ScaleRow
import CertifiedRoots.DyadicRecovery.Choices

/-!
# From one grid and two endpoint selections to the assembled guarantee

The input here is the original polynomial after stripping origin
factors. The orientation is chosen from the absolute value of the
zero. The analytic assumptions supplied for a chart concern its local
models and traversal. Neither the margin left by the other selection
nor simplicity or separation of any polynomial is a hypothesis.
-/

namespace CertifiedRoots.DyadicRecovery.Endpoint

open Polynomial Finset Oriented Trace FastStage2 TropicalStage1
open Boxes (Entry collect)

noncomputable section

def q (a : Plan.Input) (g : ℕ) (p : ℂ[X]) (i j : ℤ) : ℂ[X] :=
  output p a.n (delta a g false i) (delta a g true j)

def rho (a : Plan.Input) (g : ℕ) : ℝ := 1/2^(a.J g+a.C g+16)

structure Local (a : Plan.Input) (g : ℕ) (p : ℂ[X]) (i j : ℤ)
    (used : Bool → Finset ℤ) (present : ℂ → Prop) (stop : Prop) (b : Bool) (x : ℂ) where
  c : ℂ
  σ : ℂ
  r : ℂ
  V : ℂ[X]
  v : ℕ → ℂ
  d : ℕ
  u : ℕ
  marks : Set ℤ
  dom : Set ℂ
  emitted : Set ℂ
  R : ℝ
  s : ℝ
  position : c+σ*r = x
  small : ‖σ‖ ≤ 1
  degree : 1 ≤ d ∧ d ≤ a.degree g
  loss : u ≤ a.loss g
  model_mass : (∑ k ∈ range (d+1), ‖v k‖)*((2:ℝ)^a.n.size)^2 ≤ 2^a.C g
  domain : r ∈ dom
  unit : ‖r‖ ≤ 1
  margin : ‖r‖ + 1/(2:ℝ)^(a.n.size+6) ≤ R
  pre : ∀ z : ℂ, ‖z‖ ≤ R →
    ‖((first p a.n (delta a g false i) b).comp (C c+C σ*X)).eval z - V.eval z‖ ≤
      1/2^a.G g
  post : ∀ z : ℂ, ‖z‖ ≤ R →
    ‖((model (row p a.n (delta a g false i) (delta a g true j) b) a.n).comp
       (C c+C σ*X)).eval z - (model v d).eval z‖ ≤ 1/2^a.G g
  recorded : ∀ k, valid g k → k ∈ marks → k ∈ used b
  selection : Selector dom V u (1/2^step a g b) (if b then j else i) marks 0 1
  count : ¬ stop → Count dom emitted
    ((model (row p a.n (delta a g false i) (delta a g true j) b) a.n).comp
       (C c+C σ*X)) v d (1/2^a.m g) (1/2^a.G g) 0 1 s
  start : 4 ≤ s
  store : ∀ w ∈ emitted, present (point b (c+σ*w))

variable {a : Plan.Input} {g : ℕ} {p : ℂ[X]} {i j : ℤ}
    {used : Bool → Finset ℤ} {present : ℂ → Prop} {stop : Prop} {b : Bool}

lemma depth (a : Plan.Input) (g : ℕ) : a.J g+a.C g+30 ≤ a.m g := by
  have := a.size_positive
  have := a.spread
  unfold Plan.Input.m
  omega

def evidence (h0 : p.coeff 0 ≠ 0) (h1 : p.coeff a.n ≠ 0) (ha : Spread a p)
    (hi : valid g i) (hj : valid g j)
    (hesc : ∀ o : Bool, (if o then j else i) ∉ used o)
    (z : ℂ) (hz : ‖point b z‖ ≤ 1)
    (l : Local a g p i j used present stop b (point b z)) :
    Assembly.Evidence (q a g p i j) a.n (a.J g) (a.C g) a.n.size present stop z := by
  have hx : ‖l.c + l.σ*l.r‖ ≤ 1 := l.position.symm ▸ hz
  have hsp : ‖p.coeff a.n / p.coeff 0‖ ≤ (2:ℝ)^a.τ := by
    have u := ha false _ (le_refl a.n)
    change 2*‖p.coeff a.n / p.coeff 0‖ ≤ (2:ℝ)^a.τ at u
    linarith [norm_nonneg (p.coeff a.n / p.coeff 0)]
  have hpres := preserved a hj i b h0 h1 hsp l.small hx
  have hmar : margin a b g ≤ 1/(2:ℝ)^(step a g b + l.u + 9 + 6) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by have := l.loss; omega)
  have hfi : (if b then j else i) ∉ l.marks := by
    intro hm
    exact hesc b (l.recorded _ (by split <;> assumption) hm)
  exact {
    reverse := b
    g := multiplier p a.n (delta a g true j) b
    base := row p a.n (delta a g false i) (delta a g true j) b
    c := l.c
    σ := l.σ
    r := l.r
    p := (model (row p a.n (delta a g false i) (delta a g true j) b) a.n).comp
           (C l.c+C l.σ*X)
    f := (first p a.n (delta a g false i) b).comp (C l.c+C l.σ*X)
    V := l.V
    a := l.v
    d := l.d
    m := a.m g
    E := step a g b
    u := l.u
    i := if b then j else i
    marks := l.marks
    dom := l.dom
    emitted := l.emitted
    R := l.R
    s := l.s
    orient := identity (interval a hj true).1 p a.n _ b
    normed := hz
    mass := mass a hi hj ha b
    position := l.position
    small := l.small
    change := rfl
    degree := ⟨l.degree.1,l.degree.2.trans ((a.degree_bound g).2.trans (Nat.lt_size_self a.n).le)⟩
    depth := depth a g
    loss := by have := l.loss; have := loss a g b; omega
    model_mass := l.model_mass
    domain := l.domain
    unit := l.unit
    margin := l.margin
    pre := l.pre
    post := l.post
    later := hpres.1.trans hmar
    later_slope := hpres.2.trans hmar
    chosen := hfi
    selection := l.selection
    count := l.count
    start := l.start
    store := l.store
  }

/-- Conditional on the chart error estimates, traversal and stream
correspondence, even a prefix ending at the degree has the global
guarantee. Any escaped pair of grid positions suffices. -/
theorem complete {δ : ℝ} (hδ : 0 < δ)
    {f : ℕ → ℝ} (hf : IsDiscreteConcave a.n f)
    (hcoeff : ∀ k ≤ a.n, ‖p.coeff k‖ ≤ Real.exp (f k))
    (h0 : p.coeff 0 ≠ 0) (h1 : p.coeff a.n ≠ 0) (ha : Spread a p)
    (hi : valid g i) (hj : valid g j) (hoi : i ∉ used false) (hoj : j ∉ used true)
    (xs : List (Entry (q a g p i j) (rho a g) δ))
    (charts : ∀ b z, (q a g p i j).IsRoot z → ‖point b z‖ ≤ 1 →
      Nonempty (Local a g p i j used (fun w => ∃ e ∈ xs, e.z=w)
        ((collect xs).length = a.n) b (point b z))) :
    ∃ h : (collect xs).length = a.n,
      Near a.n f p (prodPoly (p.coeff a.n) (Boxes.row (collect xs) h Entry.x)) (1/(2:ℝ)^a.b) := by
  have hD : a.n.size+6 ≤ a.C g := by unfold Plan.Input.C; split <;> omega
  have hB : a.b+2*a.n.size+2 ≤ a.J g+a.C g+16 := by
    unfold Plan.Input.J Plan.Input.high Plan.Input.C
    split <;> omega
  have he : ∀ b : Bool, (if b then j else i) ∉ used b := by
    intro b
    cases b <;> assumption
  apply Assembly.all_roots hδ a.positive (Nat.lt_size_self _) hD hB hf p hcoeff h0
    (shift a.n (delta a g false i) (delta a g true j))
    (fun k _ => (perturbed a hi hj k).1) (fun k _ => (perturbed a hi hj k).2)
    (full_degree a.positive h1 (interval a hj true).1) (coeff_output a.positive) xs
  intro z hz
  obtain ⟨b,hb⟩ : ∃ b, ‖point b z‖ ≤ 1 := by
    by_cases h : ‖z‖ ≤ 1
    · exact ⟨false,h⟩
    · exact ⟨true,by simpa [point] using inv_le_one_of_one_le₀ (le_of_not_ge h)⟩
  exact ⟨evidence h0 h1 ha hi hj he z hb (Classical.choice (charts b z hz hb))⟩

end
end CertifiedRoots.DyadicRecovery.Endpoint
