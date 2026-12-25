import CertifiedRoots.DyadicRecovery.Plan
import CertifiedRoots.DyadicRecovery.Words

/-! Precision for the multiscale traversal in dyadic_depth. The
single-level restart uses a different precision field. -/
namespace CertifiedRoots.AllRoots
open DyadicRecovery.Plan

def extent (a : Input) (g : ℕ) := max (a.degree g) (max (a.m g+7) (a.D g))

def fullBits (a : Input) (g : ℕ) :=
  a.G g+a.n.size+18+32*a.degree g+64*(extent a g).size+320

lemma precision_le {a : Input} {g : ℕ} (hv : a.Valid g) : fullBits a g ≤ 1050*a.L := by
  have hs := hv.short
  have hl := a.length_bound
  have depth := hv.depth
  have sel := hv.selector
  have he : extent a g ≤ 31*a.L+7 := by unfold extent; omega
  have h := DyadicRecovery.depth_size hl he
  have := hv.model
  have : a.n.size+18 ≤ a.L := by
    have := a.spread
    unfold Input.L; omega
  unfold fullBits; omega

lemma precision_floor {a : Input} {g E : ℕ} (h : E ≤ a.high g) :
    E+(a.degree g).size+7 ≤ fullBits a g := by
  have := Nat.size_le_size (a.degree_bound g).2
  unfold fullBits Input.G Input.J
  omega

theorem precision_covers (a : Input) (g : ℕ) :
    4*(extent a g+1)^2*2^(5*a.degree g+2*(extent a g).size+4)*2^(a.degree g)*
      2^(a.G g+20*a.degree g+200) ≤ 2^fullBits a g :=
  DyadicRecovery.full_precision ..

end CertifiedRoots.AllRoots
