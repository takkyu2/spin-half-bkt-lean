module

public import Half.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-! A scalar Taylor estimate controlled by the two endpoint exponentials. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Form

open Matrix
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {A B T : Mat I ℝ}
  {x y s t r c d : ℝ} {u v w z : I → ℝ} {m n : ℕ}


def both (s : ℝ) := Real.exp s + Real.exp (-s)

theorem exp_both (s : ℝ) : Real.exp |s| ≤ both s := by
  rcases le_total s 0 with h|h
  · rw [abs_of_nonpos h,both]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  rw [abs_of_nonneg h,both]
  exact le_add_of_nonneg_right (Real.exp_pos _).le

theorem linear (s : ℝ) : |s| ≤ both s :=
  (le_add_of_nonneg_right zero_le_one).trans ((Real.add_one_le_exp _).trans (exp_both _))

theorem quadratic (s : ℝ) : |s^2/2| ≤ both s := by
  rw [abs_of_nonneg (by positivity : 0 ≤ s^2/2)]
  have hh := Real.pow_div_factorial_le_exp |s| (abs_nonneg _) 2
  norm_num [Nat.factorial] at hh
  exact hh.trans (exp_both _)

theorem cubic (s : ℝ) : |s|^3 ≤ 6 * both s := by
  have hh := Real.pow_div_factorial_le_exp |s| (abs_nonneg _) 3
  norm_num [Nat.factorial] at hh
  linarith only [hh,exp_both s]

theorem both_nn (s : ℝ) : 0 ≤ both s := (abs_nonneg s).trans (linear s)

def gap (x s : ℝ) := Real.exp (x*s) - 1 - x*s - x^2*(s^2/2)

theorem remainder (hx : 0 ≤ x) (hx' : x ≤ 1/2) (s : ℝ) :
    |gap x s| ≤ 100*x^3 * both s := by
  by_cases he : |x*s| ≤ 1
  · have ht := Real.exp_bound he (by decide : 0 < 3)
    norm_num [sum_range_succ,Nat.factorial] at ht
    rw [show gap x s = Real.exp (x*s) - (1+x*s+(x*s)^2/2) by unfold gap; ring]
    rw [abs_of_nonneg hx] at ht
    linarith only [ht,mul_le_mul_of_nonneg_left (cubic s) (pow_nonneg hx 3),
      show 0 ≤ x^3 * both s from mul_nonneg (by positivity) (both_nn s)]
  have hu : 1 ≤ x * |s| := by simpa only [abs_mul,abs_of_nonneg hx] using (not_le.mp he).le
  have h₁ : 1 ≤ (x*|s|)^3 := one_le_pow₀ hu
  have h₂ : x * |s| ≤ (x*|s|)^3 := le_self_pow₀ hu (by decide)
  have h₃ : (x * |s|)^2 ≤ (x*|s|)^3 := pow_le_pow_right₀ hu (by decide)
  have ht : Real.exp (x*s) ≤ 48*x^3 * both s := by
    have hh : 1 ≤ 48*x^3 * Real.exp (|s|/2) := by
      have h := Real.pow_div_factorial_le_exp (|s|/2) (by positivity) 3
      norm_num [Nat.factorial] at h
      linarith only [h₁,mul_le_mul_of_nonneg_left h (pow_nonneg hx 3)]
    refine le_trans (b := 48*x^3 * Real.exp (|s|/2) * Real.exp (x*s))
      (le_mul_of_one_le_left (Real.exp_pos _).le hh) ?_
    rw [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (Real.exp_le_exp.mpr ?_).trans (exp_both s)
    linarith only [mul_le_mul_of_nonneg_right hx' (abs_nonneg s),
      mul_le_mul_of_nonneg_left (le_abs_self s) hx]
  rw [gap]
  refine (abs_sub ..).trans ?_
  have h₄ := (abs_sub (Real.exp (x*s)-1) (x*s)).trans
    (add_le_add_left (abs_sub ..) _)
  rw [abs_of_pos (Real.exp_pos _),abs_one,abs_mul,abs_of_nonneg hx] at h₄
  rw [abs_of_nonneg (by positivity : 0 ≤ x^2*(s^2/2))]
  rw [mul_pow,sq_abs] at h₃
  linarith only [h₁,h₂,h₃,h₄,ht,mul_le_mul_of_nonneg_left (cubic s) (pow_nonneg hx 3),
    show 0 ≤ x^3 * both s from mul_nonneg (by positivity) (both_nn s)]

end Form
end Half
