import CertifiedRoots.AllRoots.Tensor
import CertifiedRoots.AllRoots.Chunks
import CertifiedRoots.AllRoots.Disks

/-! From the per-chunk precision W to the all-scale error budget
of the explicit orbit expansion. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Orbit
open Polynomial Finset FastStage2 Bounds.Scalar
variable {n s q r : ℕ} {p f g F G : ℂ[X]} {u : ℝ}

def extra (n : ℕ) := (3*n.size+1)/2
def quantum (n : ℕ) (u : ℝ) := u/(1024*2^(extra n))

lemma quantum_bits (b n : ℕ) :
    quantum n (1/2^b) = 1/(2:ℝ)^(b+extra n+10) := by
  rw [quantum,pow_add,pow_add]
  field_simp
  norm_num

lemma energy (n : ℕ) (u : ℝ) :
    4*((n:ℝ)+1)^2 * ∑ _ : Fin n, (8*quantum n u)^2 ≤ (u/64)^2 := by
  have h : (n:ℝ)+1 ≤ 2^n.size := by exact_mod_cast Nat.lt_size_self n
  have h' : ((n:ℝ)+1)^2*n ≤ ((2:ℝ)^extra n)^2 := by
    calc
      _ ≤ ((n:ℝ)+1)^3 := by nlinarith [sq_nonneg ((n:ℝ)+1)]
      _ ≤ ((2:ℝ)^n.size)^3 := pow_le_pow_left₀ (by positivity) h _
      _ ≤ _ := by
        rw [← pow_mul,← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by unfold extra; omega)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,quantum]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h' (sq_nonneg u)]

theorem displace (hu : 0 ≤ u) (hs : u ≤ 1) (c : ℂ) (y z : Fin n → ℂ)
    (err : ∀ i, ‖z i-y i‖ ≤ 8*quantum n u * ‖y i‖) :
    Stable n (prodPoly c y) (prodPoly c z) (u/64) := by
  exact (disk_guard c y z (fun _ => 8*quantum n u) (fun _ => by unfold quantum; positivity)
    err (by positivity) (by linarith) (energy n u)).relax (by linarith)

theorem emitted {s L d t : ℕ} {e : ℝ} (hs : 0 < s) (hl : 8*(L-1) ≤ s) (ht : t < L)
    (hd : 0 < d) (hu : 0 ≤ u) (he : 0 ≤ e)
    (cut : d = L ∨ 3*(7*((L-1:ℕ):ℝ)/s)^d / (d.factorial:ℝ) ≤ quantum n u)
    (grid : (∑ i ∈ range d, ((L-1).choose i:ℝ)*e) ≤ quantum n u)
    (a v : ℂ) (lo : 1/4 ≤ ‖v‖) (hv : ‖v‖ ≤ 1) (x : ℕ → ℂ)
    (error : ∀ j, ‖x j - clip d (seed v (turn s)) j‖ ≤ if j < d then e else 0) :
    ‖a*emission x t 0 - a*(v*(turn s)^t)‖ ≤
      8*quantum n u * ‖a*(v*(turn s)^t)‖ := by
  have h : 0 ≤ quantum n u := by unfold quantum; positivity
  rw [← mul_sub,norm_mul,norm_mul,norm_mul,norm_pow,turn_norm,one_pow,mul_one]
  refine (mul_le_mul_of_nonneg_left (chunk hs hl ht hd h he cut grid v hv x error)
    (norm_nonneg _)).trans ?_
  linarith [mul_le_mul_of_nonneg_left lo (mul_nonneg h (norm_nonneg a))]

/-- Error estimate used in Theorem 6.1. The two factor bounds and
the bound on the displacement of each emitted point imply stability of
the expanded list. The operation count is a separate argument. -/
theorem additive (hr : r < s) (hf : f.natDegree ≤ r) (hF : F.natDegree ≤ r)
    (hg : g.natDegree ≤ q) (hG : G.natDegree ≤ q) (hu : 0 ≤ u) (hs : u ≤ 1)
    (a : Stable r f F (u/8)) (b : Stable q g G (u/8))
    (pivot c : ℂ) (y z : Fin (s*q+r) → ℂ)
    (input : C pivot*(expand ℂ s g*f) = p)
    (output : C pivot*(expand ℂ s G*F) = prodPoly c y)
    (err : ∀ i, ‖z i-y i‖ ≤ 8*quantum (s*q+r) u * ‖y i‖) :
    Stable (s*q+r) p (prodPoly c z) (u/2) := by
  have h := (a.tensor b (by positivity) (by positivity) hr hf hF hg hG).scale pivot
  rw [input,output] at h
  refine (h.chain (displace hu hs c y z err) (by nlinarith) (by positivity)).relax ?_
  convert closure u hu hs using 1
  ring

/-- Rounding step for Corollary 6.3. Given the pre-rounding bound
`u/2` and the pointwise displacement estimate, the final bound is `u`. -/
theorem overlap (hu : 0 ≤ u) (hs : u ≤ 1) (c : ℂ) (y z : Fin n → ℂ)
    (base : Stable n p (prodPoly c y) (u/2))
    (err : ∀ i, ‖z i-y i‖ ≤ 8*quantum n u * ‖y i‖) : Stable n p (prodPoly c z) u :=
  (base.chain (displace hu hs c y z err) (by positivity) (by positivity)).relax (by nlinarith)

end CertifiedRoots.AllRoots.Orbit
