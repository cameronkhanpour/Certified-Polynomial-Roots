import CertifiedRoots.AllRoots.GroupFloors
import CertifiedRoots.DyadicRecovery.Fold
import CertifiedRoots.DyadicRecovery.FFT

/-! Cooley–Tukey in the coefficient index. Each group uses a table
of fixed-grid factors, a chirp convolution and four componentwise floors. The statement permits any positive radix widths. -/
noncomputable section
namespace CertifiedRoots.AllRoots.Transform
open Finset DyadicRecovery.Conversion DyadicRecovery.Angles

def chunks (b : ℕ) (a : ℕ) : List ℕ :=
  if a = 0 then [] else min a (b+1) :: chunks b (a-min a (b+1))
termination_by a
decreasing_by omega

theorem partition (b a : ℕ) : (chunks b a).sum = a ∧
    ∀ f ∈ chunks b a, 1 ≤ f ∧ f ≤ b+1 := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    rw [chunks]
    split
    · subst a; simp
    · obtain ⟨e,h⟩ := ih (a-min a (b+1)) (by omega)
      rw [List.sum_cons,e]
      refine ⟨by omega,?_⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl|hf
      · omega
      · exact h _ hf

def sub (r j : ℕ) (x : ℕ → ℂ) (i : ℕ) := x (r*i+j)
def mass (a : ℕ) (x : ℕ → ℂ) := ∑ i ∈ range (2^a), ‖x i‖
def value (a : ℕ) (x : ℕ → ℂ) (ω : ℂ) := ∑ i ∈ range (2^a), x i * ω^i

lemma block {M : Type*} [AddCommMonoid M] (g : ℕ → M) (r n : ℕ) :
    ∑ k ∈ range (r*n), g k = ∑ j ∈ range r, ∑ i ∈ range n, g (r*i+j) := by
  rw [sum_comm]
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

lemma decompose (a b : ℕ) (x : ℕ → ℂ) (ω : ℂ) :
    value (b+a) x ω = ∑ j ∈ range (2^b),
      value a (sub (2^b) j x) (ω^(2^b:ℕ)) * ω^j := by
  rw [value,pow_add,block]
  exact sum_congr rfl fun j _ => by simp only [value,sub,sum_mul,pow_add,pow_mul,mul_assoc]

lemma submass (a b : ℕ) {j : ℕ} (hj : j ∈ range (2^b)) (x : ℕ → ℂ) :
    mass a (sub (2^b) j x) ≤ mass (b+a) x := by
  rw [mass,mass,pow_add _ b,block _ (2^b)]
  exact single_le_sum (f:=fun j => ∑ i ∈ range (2^a), ‖x (2^b*i+j)‖)
    (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) hj

lemma size (a : ℕ) (x : ℕ → ℂ) {ω : ℂ} (hw : ‖ω‖ = 1) :
    ‖value a x ω‖ ≤ mass a x := by
  unfold value mass
  exact (norm_sum_le ..).trans (sum_le_sum fun k _ => by simp [norm_pow,hw])

def applyGrid (v : ℝ) : List ℕ → (ℕ → ℂ) → ℂ → ℂ
  | [], x, _ => x 0
  | f::fs, x, ω => Chirp.rounded v f fs.sum
      (fun j => applyGrid v fs (sub (2^f) j x) (ω^(2^f:ℕ))) ω

def error (v δ B e : ℝ) : List ℕ → ℝ
  | [] => e
  | f::fs => 2^f * ((1+5*δ)*error v δ B e fs + (5*δ*B+10*v))

lemma steps (v δ B e : ℝ) (fs : List ℕ) (hf : ∀ f ∈ fs, 1 ≤ f) :
    Steps v δ B e fs.sum (error v δ B e fs) := by
  induction fs with
  | nil => exact .start le_rfl
  | cons f fs ih =>
    rw [List.sum_cons,Nat.add_comm]
    exact .group (ih (fun i hi => hf i (by simp [hi]))) (hf f (by simp)) le_rfl

variable {v δ B e : ℝ}

lemma term {x y t ω : ℂ} (hw : ‖ω‖ = 1) (hy : ‖y‖ ≤ B) (hx : ‖x-y‖ ≤ e)
    (tw : ‖t-ω‖ ≤ 5*δ) :
    ‖x*t - y*ω‖ ≤ (1+5*δ)*e + 5*δ*B := by
  have hu : ‖t‖ ≤ 1+5*δ := by linarith [norm_sub_norm_le t ω]
  exact (product_error hx tw hy hu).trans_eq (by ring)

theorem estimate (hv : 0 < v) (ht : v ≤ 1/1024) (hu : δ ≤ 1/16) (fs : List ℕ)
    (hd : 64*((fs.sum:ℝ)+1)*v ≤ δ) (x y : ℕ → ℂ)
    (h : ∀ i < 2^fs.sum, ‖y i-x i‖ ≤ e) (hb : mass fs.sum x ≤ B) {ω : ℂ} (hw : ‖ω‖ = 1)
    (hr : ω^(2^fs.sum:ℕ) = 1) :
    ‖applyGrid v fs y ω - value fs.sum x ω‖ ≤ error v δ B e fs := by
  induction fs generalizing x y ω with
  | nil => simpa [applyGrid,value,error] using h 0 (by simp)
  | cons f fs ih =>
    rw [List.sum_cons,pow_add] at h
    rw [List.sum_cons] at hb hd hr
    have tail : 64*((fs.sum:ℝ)+1)*v ≤ δ := by
      refine le_trans ?_ hd
      gcongr; omega
    have root : (ω^(2^f:ℕ))^(2^fs.sum:ℕ) = 1 := by rw [←pow_mul,←pow_add,hr]
    let z := fun j => applyGrid v fs (sub (2^f) j y) (ω^(2^f:ℕ)) * Chirp.entry v f fs.sum ω j
    let w := fun j => value fs.sum (sub (2^f) j x) (ω^(2^f:ℕ)) * ω^j
    have unit : ‖ω^(2^f:ℕ)‖ = 1 := by simp [norm_pow,hw]
    let E := error v δ B e fs
    have charge (j) (hj : j ∈ range (2^f)) :
        ‖z j-w j‖ ≤ (1+5*δ)*E+5*δ*B := by
      have hm := (submass fs.sum f hj x).trans hb
      refine term (by simp [norm_pow,hw]) ((size _ _ unit).trans hm)
        (ih tail _ _ ?_ hm unit root) (Chirp.accurate hv ht hu f fs.sum hd hr j)
      intro i hi
      apply h
      exact lt_of_lt_of_le (show 2^f*i+j < 2^f*(i+1) by
        rw [Nat.mul_succ]; exact Nat.add_lt_add_left (mem_range.mp hj) _)
        (Nat.mul_le_mul_left _ hi)
    have round := Chirp.rounding hv ht hu hd
      (fun j => applyGrid v fs (sub (2^f) j y) (ω^(2^f:ℕ))) hr
    rw [Chirp.group_eq v f fs.sum _ hr] at round
    rw [applyGrid,List.sum_cons,decompose,error]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ j ∈ range (2^f), z j) _).trans
      ((add_le_add round le_rfl).trans ?_)
    change 10*(2:ℝ)^f*v+‖(∑ j ∈ range (2^f), z j) - ∑ j ∈ range (2^f), w j‖ ≤ _
    rw [← sum_sub_distrib]
    have t := (norm_sum_le _ (fun j => z j-w j)).trans (sum_le_sum charge)
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at t
    unfold E at t
    linarith

end CertifiedRoots.AllRoots.Transform
