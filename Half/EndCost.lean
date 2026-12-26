module

public import Half.Rational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform control of the entire Fourier tail by the two absolute endpoint weights. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

open scoped Matrix
open Cylinder

namespace Wave

variable {N l m i j u : ℕ} {q r : ℝ}


theorem single_left (a b q : ℝ) (i : ℕ) :
    |left a b q i| ≤ 2*(a^2+b^2) := by
  have hc (j) : |cs q j| ≤ 1 := Real.abs_cos_le_one _
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
  linarith only [mul_le_of_le_one_right (sq_nonneg b) (hc i),
    mul_le_of_le_one_right (abs_nonneg (a*b)) (hc (i-1)),prod_est a b,sq_nonneg a,sq_nonneg b]

theorem single_right (a b q : ℝ) (i : ℕ) :
    |right a b q i| ≤ 2*(a^2+b^2) := by
  have hc (j) : |cs q j| ≤ 1 := Real.abs_cos_le_one _
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
  linarith only [mul_le_of_le_one_right (sq_nonneg a) (hc i),
    mul_le_of_le_one_right (abs_nonneg (a*b)) (hc (i+1)),prod_est a b,sq_nonneg a,sq_nonneg b]

theorem two_ends (a b : ℝ) (hq : q ∈ Set.Ioo 0 Real.pi) (hl : 1 ≤ l)
    (hn : 4 ≤ N) (hs : 2*l ≤ N) :
    margin q * |∑ i ∈ Ico l (N+1-l), cs q i * kernel a b N i| ≤
      2*(|kernel a b N l| + |kernel a b N (N-l)|) := by
  have hx := margin_pos hq
  rcases (add_nonneg (sq_nonneg a) (sq_nonneg b)).eq_or_lt with hz|hz
  · have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    subst a b
    have h₀ : ∑ i ∈ Ico l (N+1-l), cs q i * kernel 0 0 N i = 0 := by
      refine sum_eq_zero fun i hi => ?_
      rw [mem_Ico] at hi
      rw [zero_k hn (by omega) (by omega),mul_zero]
    rw [h₀,abs_zero,mul_zero]
    positivity
  have hd := (mul_pos hx hz).trans_le (den_le a b q)
  apply le_of_mul_le_mul_left _ hz
  rw [← mul_assoc,mul_comm _ (margin q)]
  refine (mul_le_mul_of_nonneg_right (den_le a b q) (abs_nonneg _)).trans ?_
  rw [← abs_of_pos hd,← abs_mul,show N+1-l = N-l+1 by omega,
    finite_sum _ _ _ hl (by omega) (by omega)]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_right (single_left ..) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (single_right ..) (abs_nonneg _))).trans_eq (by ring)

end Wave

end Clock
end Half
