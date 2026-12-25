import CertifiedRoots.DyadicRecovery.Clearance

/-!
# Explicit rounding budget for all the root squarings

`growth` bounds one normalized exact row at distance 16. `gain`
bounds the product of all preceding error multipliers with a factor
of four of extra room at index zero. It telescopes, so the degree
loss is charged only once over all squarings.
-/

namespace CertifiedRoots.DyadicRecovery.Graeffe

open Finset Polynomial

def rounds (d : ℕ) := (d.size+4).size
def bits (d : ℕ) := (d+7)/8+12*d.size+48

noncomputable def allowance (d : ℕ) : ℝ := 1/2^(bits d)
noncomputable def x (i : ℕ) : ℝ := (1/16)^(2^i)
noncomputable def growth (d i : ℕ) : ℝ := 4^(2^i) * (1+x i)^d
noncomputable def gain (d i : ℕ) : ℝ :=
  2^(3*i+2*2^i) * ((1-x i)/(1-1/16))^d

lemma x_range (i : ℕ) : 0 ≤ x i ∧ x i ≤ 1/16 := by
  unfold x
  refine ⟨by positivity, ?_⟩
  simpa only [pow_one] using pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/16 by norm_num)
    (by norm_num) (show 1 ≤ 2^i by exact Nat.one_le_pow _ _ (by decide))

lemma growth_lower (d i : ℕ) : 1 ≤ growth d i := by
  have hx := (x_range i).1
  unfold growth
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith))

theorem gain_step (d i : ℕ) : gain d (i+1) = 8*growth d i * gain d i := by
  have hx : x (i+1) = (x i)^2 := by unfold x; rw [pow_succ (2:ℕ), pow_mul]
  have hq : (1-x (i+1))/(1-1/16) = (1+x i)*((1-x i)/(1-1/16)) := by
    rw [hx]; ring
  have h : 3*(i+1)+2*2^(i+1) = 3+2*2^i+(3*i+2*2^i) := by rw [pow_succ]; ring
  unfold gain growth
  rw [h, pow_add, pow_add (2:ℝ) 3, pow_mul (2:ℝ) 2, hq, mul_pow]
  ring

lemma gain_lower (d i : ℕ) : 1 ≤ gain d i := by
  induction i with
  | zero => norm_num [gain, x]
  | succ i ih =>
    rw [gain_step]
    exact one_le_mul_of_one_le_of_one_le (by linarith [growth_lower d i]) ih

theorem gain_upper {d i : ℕ} (hd : 1 ≤ d) (hi : i ≤ rounds d) :
    gain d i ≤ 2^(7*d.size+22+(d+9)/10) := by
  have ha := (graeffe_growth hd).2.2.1
  have hb : 3*i + 2*2^i ≤ 7*d.size+22 := by
    apply le_trans _ ha
    unfold rounds at hi
    gcongr
  have ht := x_range i
  have hc : ((1-x i)/(1-1/16))^d ≤ 2^((d+9)/10) := by
    calc
      _ ≤ (16/15:ℝ)^d :=
        pow_le_pow_left₀ (div_nonneg (by linarith) (by norm_num)) (by
          rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1-1/16)]
          linarith) _
      _ ≤ (16/15:ℝ)^(10*((d+9)/10)) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  unfold gain
  rw [pow_add (2:ℝ) (7*d.size+22)]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hb) hc
    (pow_nonneg (div_nonneg (by linarith) (by norm_num)) _) (by positivity)

lemma allowance_pos (d : ℕ) : 0 < allowance d := by unfold allowance; positivity

theorem budget_limit {d i : ℕ} (hd : 1 ≤ d) (hi : i ≤ rounds d) :
    ((i:ℝ)+1)*gain d i*allowance d < 1/64 := by
  have hb : (↑(rounds d) + 1 : ℝ)*2^(7*d.size+22+(d+9)/10+6) < 2^(bits d) := by
    unfold rounds bits
    exact_mod_cast (graeffe_growth hd).2.2.2
  have h := mul_le_mul (show (i:ℝ)+1 ≤ ↑(rounds d)+1 by exact_mod_cast Nat.succ_le_succ hi)
    (gain_upper hd hi) (show 0 ≤ gain d i by linarith [gain_lower d i]) (by positivity)
  rw [pow_add (2:ℝ) _ 6] at hb
  unfold allowance
  field_simp
  linarith

lemma growth_upper {d i : ℕ} (hd : 1 ≤ d) (hi : i ≤ rounds d) :
    2*growth d i < 2^(d+4*(d.size+6)+8) := by
  have hn : 2^i ≤ 2*(d.size+4) :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans (graeffe_growth hd).2.1
  have hx := x_range i
  unfold growth
  calc
    _ ≤ 2*(4^(2^i)*(2:ℝ)^d) := by gcongr; all_goals linarith
    _ = (2:ℝ)^(2*2^i+d+1) := by
      rw [pow_succ, pow_add, pow_mul]
      ring
    _ < _ := pow_lt_pow_right₀ (by norm_num) (by omega)

/-- The actual gain recurrence, including every floor error, remains
strictly below the stopping threshold. -/
theorem bounded_error {d : ℕ} (hd : 1 ≤ d) (E : ℕ → ℝ)
    (h0 : E 0 ≤ allowance d)
    (hstep : ∀ i < rounds d, E i ≤ 1/64 →
      E (i+1) ≤ 8*growth d i*E i + allowance d) :
    ∀ i ≤ rounds d, E i < 1/64 := by
  have h : ∀ i ≤ rounds d, E i ≤ ((i:ℝ)+1)*gain d i*allowance d := by
    intro i hi
    induction i with
    | zero =>
      rw [Nat.cast_zero, zero_add, one_mul]
      exact h0.trans (le_mul_of_one_le_left (allowance_pos d).le (gain_lower _ _))
    | succ i ih =>
      have ih' := ih (by omega)
      refine (hstep i hi (ih'.trans (budget_limit hd (by omega)).le)).trans ?_
      have ha : 0 ≤ 8*growth d i := by linarith [growth_lower d i]
      have hc := mul_le_mul_of_nonneg_left ih' ha
      have he := le_mul_of_one_le_left (allowance_pos d).le (gain_lower d (i+1))
      rw [gain_step] at he
      rw [Nat.cast_succ, gain_step]
      linarith
  exact fun i hi => lt_of_le_of_lt (h i hi) (budget_limit hd hi)

end CertifiedRoots.DyadicRecovery.Graeffe
