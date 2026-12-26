module

public import Half.Filters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Normalization identities for the fields. The formula is total at both endpoints. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half



namespace Modes

open scoped ComplexConjugate

variable {n K : ℕ} {x : ℝ}


theorem A_sq (K : ℕ) (h : |x| ≤ 1) : A K x ^2 = U K x := Real.sq_sqrt (U_nn K h)
theorem B_sq (K : ℕ) (h : |x| ≤ 1) : B K x ^2 = V K x := Real.sq_sqrt (V_nn K h)

theorem V_id (K : ℕ) (x : ℝ) : (1-x) * V K x = (1+x) * U K x := by
  by_cases hh : 1-x = 0
  · have hx : x = 1 := by linarith
    simp [hx,U,filterW]
  rw [V,mul_div_cancel₀ _ hh,mul_comm]

theorem U_le (K : ℕ) (h : |x| ≤ 1) : U K x ≤ (K:ℝ)^2 / 2 * (1-x) := by
  have hv := abs_le.mp h
  have he := mul_le_mul_of_nonneg_left (filter_bound K (sq_nonneg x) (range_sq h))
    (show 0 ≤ 1+x by linarith)
  have ht : (1+x)^2 ≤ 4 := by nlinarith
  have hs : 0 ≤ (K:ℝ)^2 * (1-x) := mul_nonneg (sq_nonneg _) (by linarith)
  unfold U
  linarith only [he,mul_le_mul_of_nonneg_left ht hs]

theorem A_le (K : ℕ) (h : |x| ≤ 1) : |A K x| ≤ K := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,A_sq K h]
  refine (U_le K h).trans ?_
  nlinarith [mul_nonneg (sq_nonneg (K:ℝ)) (show 0 ≤ 1+x by linarith [abs_le.mp h])]

theorem B_le (K : ℕ) (h : |x| ≤ 1) : |B K x| ≤ K := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,B_sq K h]
  rcases (abs_le.mp h).2.eq_or_lt with hh|hh
  · subst x; simp [V]
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hh)).mp
  rw [V_id]
  nlinarith [mul_nonneg (U_nn K h) (sub_pos.mpr hh).le,U_le K h]

theorem filter_identity (K : ℕ) (h : |x| ≤ 1) :
    (1-x^2)*filterW K (x^2)^2 = gap K x ^2 := by
  rw [filterW,div_pow,Real.sq_sqrt (sub_nonneg.mpr (range_sq h))]
  rcases (range_sq h).eq_or_lt with he|he
  · simp [he,gap]
  exact mul_div_cancel₀ _ (sub_pos.mpr he).ne'

theorem product (K : ℕ) (h : |x| ≤ 1) :
    4*(1-x)*A K x * B K x = W x - save K x := by
  rw [save,show W x - W x * (1 - gap K x) = W x * gap K x by ring]
  have hw : 0 ≤ W x := by unfold W; linarith [abs_le.mp h]
  have hn : 0 ≤ 1-x := by linarith [abs_le.mp h]
  apply (sq_eq_sq₀ (by unfold A B; positivity) (by unfold gap; positivity)).mp
  rw [mul_pow,mul_pow,A_sq K h,B_sq K h]
  calc
    _ = 16 * (1-x^2) * U K x ^ 2 := by
      linarith only [congrArg (fun t => 16 * (1-x) * U K x * t) (V_id K x)]
    _ = _ := by
      rw [mul_pow,← filter_identity K h]
      unfold W U
      ring

theorem mode_cost (K : ℕ) (h : |x| ≤ 1) :
    2 * (1-x) * B K x ^2 = (1+x)^2 * filterW K (x^2) / 4 := by
  rw [B_sq _ h,mul_assoc,V_id,U]
  ring

end Modes
end Half
