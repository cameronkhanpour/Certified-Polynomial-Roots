import CertifiedRoots.AllRoots.Certificates

/-! Exact cross multiplication in the streaming adjacent-coefficient
test. On reading x[i+1] the scan checks b[i]. A zero denominator
after an update is absorbing. The true leading error is zero. -/
namespace CertifiedRoots.AllRoots.Ratio
open Polynomial

def mass (x : ℕ → ℕ) (i : ℕ) := x i + min (if i = 0 then 0 else x (i-1)) (x (i+1))

def push (old : ℕ × ℕ) (b d : ℕ) : ℕ × ℕ :=
  if old.2 = 0 then old else if old.1*d < b*old.2 then (b,d) else old

def scan (x b : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | j+1 => push (scan x b j) (b j) (mass x j)

private theorem monotone (s : ℕ × ℕ) (z d : ℕ) (ok : 0 < (push s z d).2) :
    0 < s.2 ∧ s.1 * (push s z d).2 ≤ (push s z d).1 * s.2 ∧
      z * (push s z d).2 ≤ (push s z d).1 * d := by
  unfold push at *
  split_ifs at * <;> simp_all
  omega

theorem bounds (x b : ℕ → ℕ) (n : ℕ) (pos : 0 < (scan x b n).2) :
    ∀ i < n, b i * (scan x b n).2 ≤ (scan x b n).1 * mass x i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    obtain ⟨hp,le,now⟩ := monotone _ _ _ (show
      0 < (push (scan x b n) (b n) (mass x n)).2 from pos)
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · exact now
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ = b i * (scan x b n).2 * (scan x b (n+1)).2 := by ring
      _ ≤ (scan x b n).1 * mass x i * (scan x b (n+1)).2 :=
        Nat.mul_le_mul_right _ (ih hp i lt)
      _ = (scan x b n).1 * (scan x b (n+1)).2 * mass x i := by ring
      _ ≤ (scan x b (n+1)).1 * (scan x b n).2 * mass x i := Nat.mul_le_mul_right _ le
      _ = _ := by ring

theorem sound {n : ℕ} {p q : ℂ[X]} {ε u : ℝ} (he : 0 ≤ ε) (hu : 0 ≤ u)
    (x b : ℕ → ℕ) (lo : ∀ i ≤ n, u * x i ≤ ‖p.coeff i‖)
    (hi : ∀ i < n, ‖(q-p).coeff i‖ ≤ u * b i) (lead : q.coeff n = p.coeff n)
    (pos : 0 < (scan x b n).2)
    (budget : 2*((scan x b n).1 : ℝ) ≤ ε * (scan x b n).2) :
    Stable n p q ε := by
  apply adjacent (x:=fun i => u*x i) (b:=fun i => ‖(q-p).coeff i‖) he
    (fun i _ => by positivity) lo (fun _ _ => le_rfl)
  intro i hi'
  rcases Nat.eq_or_lt_of_le hi' with rfl | lt
  · simp only [coeff_sub,lead,sub_self,norm_zero,mul_zero]
    exact mul_nonneg he (add_nonneg (by positivity) (le_min
      (by split <;> positivity) (by split <;> positivity)))
  have ub : 2*(b i : ℝ) ≤ ε * mass x i := by
    have h : (b i : ℝ) * (scan x b n).2 ≤ (scan x b n).1 * (mass x i : ℝ) := by
      exact_mod_cast bounds x b n pos i lt
    have sp : 0 < ((scan x b n).2 : ℝ) := by exact_mod_cast pos
    apply le_of_mul_le_mul_right _ sp
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← mul_assoc, mul_right_comm ε]
    exact mul_le_mul_of_nonneg_right budget (by positivity)
  refine (mul_le_mul_of_nonneg_left (hi i lt) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_left_comm]
  simp only [lt.ne, ↓reduceIte]
  refine (mul_le_mul_of_nonneg_left ub hu).trans (le_of_eq ?_)
  rw [mul_left_comm]
  congr 1
  unfold mass
  split <;> simp [*,mul_add,mul_min_of_nonneg _ _ hu]
  positivity

#guard scan (fun _ => 0) (fun _ => 0) 3 == (0,1)
#guard (scan (fun _ => 0) (fun _ => 1) 2).2 == 0
#guard scan (fun i => if i = 1 then 0 else 4) (fun _ => 2) 2 == (2,4)

end CertifiedRoots.AllRoots.Ratio
