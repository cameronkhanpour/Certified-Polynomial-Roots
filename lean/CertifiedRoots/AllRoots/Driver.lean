import CertifiedRoots.AllRoots.Encoding
import CertifiedRoots.AllRoots.Ratio
import CertifiedRoots.AllRoots.Largest
import CertifiedRoots.AllRoots.Density
import CertifiedRoots.AllRoots.Disks
import CertifiedRoots.AllRoots.Recovery
import CertifiedRoots.AllRoots.Schedule

/-! A trace-driven specification for a fail-closed list of attempts
followed by deterministic recovery. All postconditions refer to the
points in the returned list. -/
noncomputable section
namespace CertifiedRoots.AllRoots
open Finset Polynomial DyadicRecovery DyadicRecovery.Rows DyadicRecovery.Boxes DyadicRecovery.Endpoint DyadicRecovery.Oriented

/-- A successful attempt must supply a witness to a sufficient test.
A declined attempt has no obligations. -/
inductive Test (n : ℕ) (p q : ℂ[X]) (ε : ℝ) : Prop where
  | disks {D : ℝ} (c : ℂ) (r z : Fin n → ℂ) (e : Fin n → ℝ)
      (initial : p = FastStage2.prodPoly c r) (final : q = FastStage2.prodPoly c z)
      (nn : ∀ i, 0 ≤ e i) (matchDisk : ∀ i, ‖z i - r i‖ ≤ e i * ‖r i‖)
      (hd : 0 ≤ D) (small : D ≤ 1/64)
      (checked : 4*((n:ℝ)+1)^2 * ∑ i, (e i)^2 ≤ D^2) (budget : 3*D/8 ≤ ε)
  | universal {E : ℝ} (he : 0 ≤ E) (lead : q.coeff n = p.coeff n)
      (b : ∀ R, 0 < R → ∀ i < n, ∃ j ≤ n, wt R (q-p) i ≤ E * wt R p j)
      (budget : n*E ≤ ε)
  | density {B D K : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ D)
      (cap : ∀ i ≤ n, ‖(q-p).coeff i‖ ≤ D*B)
      (pre : ∀ m ≤ n+1, (m:ℝ)*B ≤ K * ∑ i ∈ range m, ‖p.coeff i‖)
      (post : ∀ m ≤ n+1, (m:ℝ)*B ≤ K * ∑ i ∈ range m, ‖p.coeff (n-i)‖)
      (budget : D*K ≤ ε)
  | adjacent {x b : ℕ → ℝ} (hx : ∀ i ≤ n, 0 ≤ x i)
      (lo : ∀ i ≤ n, x i ≤ ‖p.coeff i‖) (hi : ∀ i ≤ n, ‖(q-p).coeff i‖ ≤ b i)
      (check : ∀ i ≤ n, 2*b i ≤ ε * (x i +
        min (if i = 0 then 0 else x (i-1)) (if i = n then 0 else x (i+1))))
  | scan {u : ℝ} (hu : 0 ≤ u) (x b : ℕ → ℕ)
      (lo : ∀ i ≤ n, u * x i ≤ ‖p.coeff i‖)
      (hi : ∀ i < n, ‖(q-p).coeff i‖ ≤ u * b i) (lead : q.coeff n = p.coeff n)
      (pos : 0 < (Ratio.scan x b n).2)
      (budget : 2*((Ratio.scan x b n).1 : ℝ) ≤ ε * (Ratio.scan x b n).2)
  | transport (A : ℕ → ℕ → ℝ)
      (nn : ∀ i j, 0 ≤ A i j)
      (rows : ∀ i ≤ n, ∑ j ∈ range (n+1), A i j ≤ ε)
      (cols : ∀ j ≤ n, ∑ i ∈ range (n+1), A i j ≤ ε)
      (bound : ∀ R, 0 < R → ∀ i ≤ n, wt R (q-p) i ≤ ∑ j ∈ range (n+1), A i j * wt R p j)

variable {p q : ℂ[X]} {n : ℕ} {ε : ℝ} {a : Plan.Input}

theorem Test.sound (h : Test n p q ε) (he : 0 < ε) : Stable n p q ε := by
  cases h with
  | disks c r z e initial final nn matched hd small checked b =>
      rw [initial,final]
      exact (disk_guard c r z e nn matched hd small checked).relax b
  | universal h a c b => exact (AllRoots.universal h a c).relax b
  | density hb hd cap pre post b => exact (AllRoots.density hb hd cap pre post).relax b
  | adjacent h lo hi check => exact AllRoots.adjacent he.le h lo hi check
  | scan hu x b lo hi lead pos budget => exact Ratio.sound he.le hu x b lo hi lead pos budget
  | transport A nn r c b => exact AllRoots.transport he A nn r c b

def Covered (a : Plan.Input) (g : ℕ) (p : ℂ[X]) (δ : ℝ) (front : Journal a g)
    (back : ℤ → Journal a g)
    (entries : List (Entry (Endpoint.q a g p front.index (back front.index).index)
      (rho a g) δ)) : Prop :=
    let i := front.index
    let j := (back i).index
    let used := fun o : Bool => if o then (back i).used else front.used
    ∀ b z, (Endpoint.q a g p i j).IsRoot z → ‖point b z‖ ≤ 1 →
      Nonempty (Local a g p i j used (fun w => ∃ e ∈ entries, e.z=w)
        ((collect entries).length = a.n) b (point b z))

/-- Kernel interface on the recovery branch. The completed plan fixes
both journal sizes. Each box carries a local root witness, and chart
certificates cover the zeros of the common perturbed polynomial. -/
structure Search (a : Plan.Input) (p : ℂ[X]) where
  points : List ℂ
  trace : ∃ g, a.Run (a.n.size+1) g ∧ ∃ δ : ℝ, 0 < δ ∧
    ∃ (front : Journal a g) (back : ℤ → Journal a g)
      (xs : List (Entry (Endpoint.q a g p front.index (back front.index).index) (rho a g) δ)),
      Covered a g p δ front back xs ∧ (∀ e ∈ xs, Dyadic e.x) ∧ points = (collect xs).map Entry.x

theorem Search.dyadic (s : Search a p) : ∀ z ∈ s.points, Dyadic z := by
  obtain ⟨_,_,_,_,_,_,xs,_,h,out⟩ := s.trace
  rw [out]
  intro z hz
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
  exact preserved xs h [] (by simp) e he

private theorem map_eq {Q : ℂ[X]} {r δ : ℝ} (xs : List (Entry Q r δ))
    (h : xs.length = n) : xs.map Entry.x = List.ofFn (Boxes.row xs h Entry.x) := by
  subst n
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [Boxes.row]

theorem Search.sound (s : Search a p) (h0 : p.coeff 0 ≠ 0)
    (h1 : p.coeff a.n ≠ 0) (ha : Spread a p) (budget : 1/(2:ℝ)^a.b ≤ ε) :
    s.points.length = a.n ∧ Stable a.n p (product (p.coeff a.n) s.points) ε := by
  obtain ⟨g,run,δ,mesh,front,back,xs,charts,_,out⟩ := s.trace
  obtain ⟨h,le⟩ := (recover run mesh h0 h1 ha front back).2.2 xs charts
  rw [out]
  refine ⟨by simp [h],?_⟩
  rw [map_eq _ h,as_list]
  exact le.relax budget

structure Accepted (n : ℕ) (p : ℂ[X]) (ε : ℝ) where
  points : List ℂ
  length : points.length = n
  encoded : ∀ z ∈ points, Dyadic z
  test : Test n p (product (p.coeff n) points) ε

abbrev Attempts (n : ℕ) (p : ℂ[X]) (ε : ℝ) := List (Option (Accepted n p ε))

/-- Recovery data are required only when every optional attempt declined. -/
def solve (a : Plan.Input) (xs : Attempts a.n p ε)
    (restart : xs.findSome? id = none → Search a p) (l : ℕ) : List ℂ :=
  (match h : xs.findSome? id with
   | some hit => hit.points
   | none => (restart h).points) ++ List.replicate l 0

theorem solve_dyadic (xs : Attempts a.n p ε)
    (restart : xs.findSome? id = none → Search a p) (l : ℕ) :
    ∀ z ∈ solve a xs restart l, Dyadic z := by
  intro z hz
  unfold solve at hz
  rcases List.mem_append.mp hz with claim | zeros
  · split at claim
    · next hit _ => exact hit.encoded z claim
    · next h => exact (restart h).dyadic z claim
  · rw [(List.mem_replicate.mp zeros).2]
    exact zero_dyadic

theorem solve_correct (xs : Attempts a.n p ε)
    (restart : xs.findSome? id = none → Search a p) (l : ℕ)
    (h0 : p.coeff 0 ≠ 0) (h1 : p.coeff a.n ≠ 0)
    (ha : Spread a p) (budget : 1/(2:ℝ)^a.b ≤ ε) :
    Correct (a.n+l) (X^l*p) ε (solve a xs restart l) := by
  have he : 0 < ε := lt_of_lt_of_le (by positivity) budget
  unfold solve
  split
  · next hit _ => exact restore hit.length he (hit.test.sound he) l
  · next h =>
      obtain ⟨len,stable⟩ := (restart h).sound h0 h1 ha budget
      exact restore len he stable l


/-- Connect the common binary64 scaling and bit lengths to the input
budget. The integer comparison and the component bounds are explicit. -/
theorem binary64 (degree : p.natDegree = a.n) (xs : Attempts a.n p ε)
    (restart : xs.findSome? id = none → Search a p) (l : ℕ)
    (h0 : p.coeff 0 ≠ 0) (h1 : p.coeff a.n ≠ 0)
    (b : ℕ → ℕ) (hτ : a.τ = measuredSpread a.n b)
    (A : ℝ) (hA : 0 < A) (eq : ∀ j ≤ a.n, A * peak (p.coeff j) = b j)
    {e f : ℕ} (low : e ≤ 1074) (high : f ≤ 1024)
    (scale : A ≤ 2^e) (upper : ∀ j ≤ a.n, peak (p.coeff j) < 2^f)
    (budget : 1/(2:ℝ)^a.b ≤ ε) :
    let z := solve a xs restart l
    let P := X^l*p
    let Q := product (P.coeff P.natDegree) z
    a.τ ≤ 2100 ∧ (∀ u ∈ z, Dyadic u) ∧ Correct P.natDegree P ε z ∧
      Q.natDegree = P.natDegree ∧ Q.roots = (z : Multiset ℂ) := by
  obtain ⟨lim,ha⟩ := measured h0 h1 b hτ A hA eq e f scale upper
  have stable := solve_correct xs restart l h0 h1 ha budget
  have nz : p ≠ 0 := by intro h; simp [h] at h0
  have hd : (X^l*p).natDegree = a.n+l := by rw [natDegree_X_pow_mul l nz,degree]
  dsimp only
  rw [hd]
  refine ⟨by omega,solve_dyadic xs restart l,stable,?_⟩
  rw [coeff_X_pow_mul]
  obtain ⟨_,len,roots⟩ := product_spec h1 (solve a xs restart l)
  exact ⟨len.trans stable.length,roots⟩

end CertifiedRoots.AllRoots
