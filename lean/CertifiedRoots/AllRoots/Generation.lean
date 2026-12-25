import CertifiedRoots.AllRoots.GridCount
import CertifiedRoots.AllRoots.GridJournal
import CertifiedRoots.AllRoots.Measured
import CertifiedRoots.AllRoots.Coordinates
import CertifiedRoots.AllRoots.Driver
import CertifiedRoots.AllRoots.Storage

/-! Totality of the mathematical search. Finite quadtree traversals
generate both selections and the entries of one common perturbed row.
The same scheduled integer rows determine both the marks and count
records, including the terminal linear test. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Traversal
open Polynomial Finset DyadicRecovery DyadicRecovery.Endpoint DyadicRecovery.Oriented DyadicRecovery.Trace
open scoped Classical
variable {a : Plan.Input} {g : ℕ} {p : ℂ[X]} {i j : ℤ}

def Pre (A : Atlas a g) (p : ℂ[X]) (s : ℝ) (b : Bool)
    (book : Journal a g) : Prop :=
  ∀ c, ∃ V : ℂ[X], ∃ marks : Finset ℤ,
    (∀ z : ℂ, ‖z‖ ≤ (A.frame c).R →
      ‖((A.frame c).localize (first p a.n s b)).eval z - V.eval z‖ ≤ err a g) ∧
    (∀ k, valid g k → k ∈ marks → k ∈ book.used) ∧
    Selector (region a (A.frame c)) V (a.loss g) (side (step a g b)) book.index marks 0 1

lemma restrict {f : Frame} {u : ℕ} {r : ℝ} {V : ℂ[X]} {k : ℤ} {marks : Set ℤ}
    {c : ℂ} {s : ℝ} (h : Selector domain V u r k marks c s) :
    Selector (region a f) V u r k marks c s := by
  induction h with
  | endCell h => exact .endCell (fun x hx => h x hx.1)
  | branch _ ih => exact .branch ih

structure Preparation (A : Atlas a g) (p : ℂ[X]) (s : ℝ) (b : Bool) where
  book : Journal a g
  tree : Fin (a.charts g) → Work.Pass (a.degree g)
  samples : Grid.Family a g (a.D g) tree
  tracked : ∀ c k, book.visits c k = (cells (tree c).f k).card
  pre : Pre A p s b book

def make_pre (A : Atlas a g) (hv : a.Valid g) (ha : Spread a p) (s : ℝ) (b : Bool)
    (hs : (if b then s else 0) ∈ Set.Icc (0:ℝ) 1) :
    Preparation A p s b := by
  let w := row p a.n (if b then s else 0) 0 b
  let E := step a g b
  let M (c) : Model a g (A.frame c) (first p a.n s b) :=
    Classical.choose ((A.fits c).2 w (scaled_bound ha b hs ⟨le_rfl,zero_le_one⟩))
  let V := fun c => model (M c).v (a.degree g)
  have chart (c) : Grid.Chart a g (V c) := Grid.model_chart (M c)
  let book := Grid.journal a g E hv V chart
  refine ⟨book,fun c => (Grid.selectTree (chart c) E).pass,
    fun c => (Grid.selectTree (chart c) E).samples,
    fun _ _ => rfl,fun c => ⟨V c,Grid.marks (chart c) E,
    (M c).close,Grid.recorded E hv V chart c,?_⟩⟩
  have hE : E ≤ a.high g := by unfold E step Plan.Input.high; split <;> omega
  exact restrict (Grid.select (chart c) hE book.index)

def Has (xs : List (Record a g p i j)) (b : Bool) (f : Frame) :=
  {w : ℂ | ∃ e ∈ xs, e.z = point b (f.c+f.σ*w)}

def Post (A : Atlas a g) (p : ℂ[X]) (i j : ℤ) (xs : List (Record a g p i j)) :=
  ∀ b c, ∃ M : Model a g (A.frame c) (oriented a g p i j b),
    Count (region a (A.frame c)) (Has xs b (A.frame c))
      ((A.frame c).localize (oriented a g p i j b)) M.v (a.degree g)
        (rad a g) (err a g) 0 1 128

abbrev Delivery (A : Atlas a g) (p : ℂ[X]) (i j : ℤ) :=
  (∀ b c, Model a g (A.frame c) (oriented a g p i j b)) ×
    {xs : List (Record a g p i j) // (∀ e ∈ xs, Dyadic e.x) ∧ Post A p i j xs}

def make_post (A : Atlas a g) (h0 : p.coeff 0 ≠ 0) (hn : p.coeff a.n ≠ 0)
    (ha : Spread a p) (hi : valid g i) (hj : valid g j) :
    Delivery A p i j := by
  let M (b : Bool) (c) : Model a g (A.frame c) (oriented a g p i j b) :=
    Classical.choose ((A.fits c).2 (finalRow a g p i j b)
      (scaled_bound ha b (delta_unit a hi _) (delta_unit a hj _)))
  let K := Σ bc : Bool × Fin (a.charts g), ↥(Grid.tips (M bc.1 bc.2))
  let L : List K := univ.toList
  have claim (k : K) := entry_of_witness h0 hn ha hi hj k.1.1 (A.fits k.1.2).1
    (Grid.witness (M k.1.1 k.1.2) k.2.prop)
  let out (k) := Classical.choose (claim k)
  have data (k) := Classical.choose_spec (claim k)
  refine ⟨M,L.map out,?_,?_⟩
  · intro e he
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp he
    exact (data k).1
  intro b c
  refine ⟨M b c,Grid.trace (M b c) _ ?_⟩
  intro t ht
  let k : K := ⟨(b,c),t,ht⟩
  obtain ⟨z,near,hz,eq,_⟩ := (data k).2
  exact ⟨z,⟨out k,List.mem_map.mpr ⟨k,by simp [L],rfl⟩,eq⟩,near,hz⟩

theorem covered_trace (A : Atlas a g) (front : Journal a g) (back : ℤ → Journal a g)
    (hf : Pre A p 0 false front)
    (hb : Pre A p (delta a g false front.index) true (back front.index))
    (xs : List (Record a g p front.index (back front.index).index))
    (post : Post A p front.index (back front.index).index xs) :
    Covered a g p (mesh a g) front back xs := by
  let i := front.index
  let j := (back i).index
  let books := fun b : Bool => if b then back i else front
  intro b z _ hz
  obtain ⟨c,v,pos,unit,margin⟩ := A.cover _ hz
  have both : Pre A p (delta a g false i) b (books b) := by
    cases b
    · exact hf
    · exact hb
  obtain ⟨V,marks,pre,mem,tr⟩ := both c
  obtain ⟨M,cnt⟩ := post b c
  refine ⟨{
    c := (A.frame c).c
    σ := (A.frame c).σ
    r := v
    V := V
    v := M.v
    d := a.degree g
    u := a.loss g
    marks := ↑marks
    dom := region a (A.frame c)
    emitted := Has xs b (A.frame c)
    R := (A.frame c).R
    s := 128
    position := pos
    small := (A.fits c).1
    degree := ⟨(a.degree_bound g).1,le_rfl⟩
    loss := le_rfl
    model_mass := M.mass
    domain := ⟨unit,margin⟩
    unit := unit
    margin := margin
    pre := pre
    post := M.close
    recorded := ?_
    selection := ?_
    count := fun _ => cnt
    start := by norm_num
    store := fun _ h => h }⟩
  · cases b <;> exact mem
  · cases b <;> exact tr

/-- The scheduled sweeps refer to the same models, indices, and
subdivision trees used in the list proof. -/
structure Execution (a : Plan.Input) (p : ℂ[X]) where
  g : ℕ
  valid : a.Valid g
  search : Search a p
  sweeps : Work.Sweeps a g
  measured : Grid.Measured sweeps

set_option maxHeartbeats 600000 in
def execute (h0 : p.coeff 0 ≠ 0) (hn : p.coeff a.n ≠ 0) (ha : Spread a p) :
    Execution a p := by
  let g := Classical.choose a.plan
  have plan := Classical.choose_spec a.plan
  have run := plan.1
  have hg := plan.2.1
  have hv := plan.2.2.2.1
  have capacity := (final_grid run).2.2
  let A := atlas hv
  let front := make_pre A hv ha 0 false ⟨le_rfl,zero_le_one⟩
  have hi := (front.book.chosen hg hv capacity).1
  let rev := make_pre A hv ha (delta a g false front.book.index) true (delta_unit a hi false)
  have hj := (rev.book.chosen hg hv capacity).1
  let output := make_post A h0 hn ha hi hj
  have cover := covered_trace A front.book (fun _ => rev.book)
    front.pre rev.pre output.2.val output.2.prop.2
  let selections (b : Bool) :
      Σ p : Fin (a.charts g) → Work.Pass (a.degree g), Grid.Family a g (a.D g) p :=
    if b then ⟨rev.tree,rev.samples⟩ else ⟨front.tree,front.samples⟩
  exact ⟨g,hv,⟨_,g,run,mesh a g,side_pos _,front.book,(fun _ => rev.book),
    output.2.val,cover,output.2.prop.1,rfl⟩,
    ⟨fun b => (selections b).1,fun b c => (Grid.countTree (output.1 b c)).pass⟩,
    ⟨fun b => (selections b).2,fun b c => (Grid.countTree (output.1 b c)).samples⟩⟩

def generate (h0 : p.coeff 0 ≠ 0) (hn : p.coeff a.n ≠ 0) (ha : Spread a p) :
    Search a p := (execute h0 hn ha).search

theorem scheduled (h0 : p.coeff 0 ≠ 0) (hn : p.coeff a.n ≠ 0) (ha : Spread a p)
    (hs : a.span = a.L) :
    let e := execute h0 hn ha
    Work.words e.sweeps ≤ Work.wordConstant * (a.n * (a.L:ℝ)) ∧
    (29*a.L < a.n → a.n * (a.L:ℝ) ≤ 10 * Work.words e.sweeps) ∧
    (∀ G : ℝ, 1 ≤ G → Work.indexed e.sweeps G ≤ Work.wordConstant * (a.n*(a.L:ℝ)^2*G)) ∧
    Work.live a e.g ≤ 4000000000000000*a.n + 1860*a.L^2 := by
  let e := execute h0 hn ha
  exact ⟨Work.words_le e.valid hs _,fun h => Work.words_ge e.valid hs h _,
    fun _ h => Work.indexed_le e.valid hs _ h,Work.live_le e.valid hs⟩

end CertifiedRoots.AllRoots.Traversal
