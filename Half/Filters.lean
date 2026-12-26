module

public import Half.Convolve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A squared cutoff keeps both probe and response fields bounded, even at the two poles. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half



namespace Modes

open scoped ComplexConjugate

variable {n K : ℕ} {x : ℝ}


def gap (K : ℕ) (x : ℝ) := (1 - (x^2)^K)^2
def W (x : ℝ) := (1+x)/2
def save (K : ℕ) (x : ℝ) := W x * (1 - gap K x)
def U (K : ℕ) (x : ℝ) := (1+x) * filterW K (x^2) / 8
def V (K : ℕ) (x : ℝ) := U K x * (1+x) / (1-x)
def A (K : ℕ) (x : ℝ) := Real.sqrt (U K x)
def B (K : ℕ) (x : ℝ) := Real.sqrt (V K x)

theorem filter_nn (K : ℕ) (x : ℝ) : 0 ≤ filterW K x := by unfold filterW; positivity

theorem fall {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (K : ℕ) :
    1 - t^K ≤ K * (1-t) ∧ K * (1-t)*t^K ≤ 1 := by
  have h : 0 ≤ 1-t := sub_nonneg.mpr hu
  have he := geom_sum_mul t K
  have hh : ∑ j ∈ range K, t^j ≤ ∑ _j ∈ range K, (1:ℝ) := sum_le_sum fun j _ => pow_le_one₀ ht hu
  have hi : ∑ _j ∈ range K, t^K ≤ ∑ j ∈ range K, t^j := sum_le_sum fun j hj =>
    pow_le_pow_of_le_one ht hu (mem_range.mp hj).le
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at hi hh
  constructor
  · linarith only [he,mul_le_mul_of_nonneg_right hh h]
  linarith only [he,mul_le_mul_of_nonneg_right hi h,pow_nonneg ht K]

theorem filter_bound (K : ℕ) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    filterW K t ≤ (K:ℝ)^2 * (1-t) := by
  rcases hu.eq_or_lt with rfl|h
  · simp [filterW]
  have hp : 0 < 1-t := sub_pos.mpr h
  have hh : 1-t ≤ Real.sqrt (1-t) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hp.le]
    nlinarith
  rw [filterW,div_le_iff₀ (Real.sqrt_pos.mpr hp)]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ ht hu)) (fall ht hu K).1 2).trans ?_
  rw [mul_pow,sq (1-t),← mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem range_sq (h : |x| ≤ 1) : x^2 ≤ 1 := by
  simpa using pow_le_pow_left₀ (abs_nonneg x) h 2

theorem save_range (K : ℕ) (h : |x| ≤ 1) :
    0 ≤ save K x ∧ save K x ≤ 1 ∧ (K:ℝ) * (1-x) * save K x ≤ 1 := by
  have h₁ := pow_le_one₀ (sq_nonneg x) (range_sq h) (n := K)
  have h₂ := pow_nonneg (sq_nonneg x) K
  have h₃ : 0 ≤ 1 - gap K x := by unfold gap; nlinarith
  have hx := abs_le.mp h
  have hw : 0 ≤ W x := by unfold W; linarith
  refine ⟨mul_nonneg hw h₃,(mul_le_of_le_one_right hw
    (sub_le_self _ (by unfold gap; positivity))).trans (by unfold W; linarith),?_⟩
  have hn : 0 ≤ (K:ℝ)*(1-x^2) := mul_nonneg (by positivity) (sub_nonneg.mpr (range_sq h))
  unfold save W gap
  linarith only [(fall (sq_nonneg x) (range_sq h) K).2,
    mul_nonneg hn (sq_nonneg ((x^2)^K))]

theorem U_nn (K : ℕ) (h : |x| ≤ 1) : 0 ≤ U K x :=
  div_nonneg (mul_nonneg (by linarith [abs_le.mp h]) (filter_nn ..)) (by norm_num)

theorem V_nn (K : ℕ) (h : |x| ≤ 1) : 0 ≤ V K x :=
  div_nonneg (mul_nonneg (U_nn _ h) (by linarith [abs_le.mp h])) (by linarith [abs_le.mp h])

end Modes
end Half
