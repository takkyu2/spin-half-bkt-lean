module

public import Half.Feed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform second-order control, including at large arguments. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Polar

open Matrix NormedSpace
open scoped Matrix

variable {X Y E I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [Fintype I] [DecidableEq I] {n p : ℕ} {b r : ℝ}

variable {U : Type} [Fintype U]


theorem sin_error (x : ℝ) : |Real.sin x - x| ≤ 2 * |x|^3 := by
  by_cases hx : |x| ≤ 1
  · have ht := Real.sin_bound hx
    have hh := pow_le_pow_of_le_one (abs_nonneg x) hx (show 3 ≤ 5 by decide)
    have hs := abs_le.mp (le_of_eq (abs_pow x 3))
    have hu : 0 ≤ |x|^3 := by positivity
    rw [abs_le] at ht ⊢
    constructor <;> linarith
  have hi : 1 ≤ |x| := le_of_not_ge hx
  have hh := pow_le_pow_right₀ hi (show 1 ≤ 3 by decide)
  rw [pow_one] at hh
  exact (abs_sub ..).trans (by linarith [Real.abs_sin_le_one x])

theorem cos_error (x : ℝ) : |1 - Real.cos x - x^2/2| ≤ (x^2)^2 := by
  by_cases hx : |x| ≤ 1
  · have ht := Real.cos_bound hx
    have he : |x|^4 = (x^2)^2 := by rw [show 4=2*2 by rfl,pow_mul,sq_abs]
    rw [he,abs_le] at ht
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (x^2)]
  have ht := pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) (le_of_not_ge hx) 2
  rw [one_pow,sq_abs] at ht
  rw [abs_le]
  constructor <;> nlinarith [Real.one_sub_sq_div_two_le_cos (x := x), Real.cos_le_one x]

omit [Fintype U] in
theorem cos_family (w : U → ℝ) (s : Finset U) :
    |1 - ∏ u ∈ s, Real.cos (w u)| ≤ (∑ u ∈ s, w u^2) / 2 ∧
    |1 - ∏ u ∈ s, Real.cos (w u) - (∑ u ∈ s, w u^2) / 2| ≤ (∑ u ∈ s, w u^2)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,sum_insert ha]
    let P := ∏ u ∈ s, Real.cos (w u)
    let D := ∑ u ∈ s, w u ^ 2
    let x := w a
    have hc : |1 - Real.cos x| ≤ x^2 / 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
      linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
    have hh : 0 ≤ D := by unfold D; positivity
    constructor
    · rw [show 1 - Real.cos x * P = 1 - Real.cos x + Real.cos x * (1-P) by ring]
      apply (abs_add_le ..).trans
      rw [abs_mul,add_div]
      exact add_le_add hc ((mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        ih.1)
    have he := mul_le_mul hc ih.1 (abs_nonneg _) (by positivity)
    rw [← abs_mul] at he
    change |1 - Real.cos x * P - (x^2 + D)/2| ≤ (x^2 + D)^2
    have h₁ : |1 - P - D/2| ≤ D^2 := ih.2
    have h₂ : |(1 - Real.cos x) * (1-P)| ≤ x^2/2 * (D/2) := he
    have h₃ := cos_error x
    rw [abs_le] at h₁ h₂ h₃ ⊢
    constructor <;> linarith [mul_nonneg (sq_nonneg x) hh]

end Polar
end Half
