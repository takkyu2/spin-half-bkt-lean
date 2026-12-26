module

public import Half.ModeDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Low-frequency projections and the cost of changing boundary values in a test. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half



namespace Modes

open scoped ComplexConjugate

variable {n K : ℕ} {x : ℝ}

variable [NeZero n]


def low (K : ℕ) (v : G n → ℝ) := ∑ k, save K (γ k) * spec k v

theorem projection {v w : G n → ℝ} {u : Bool → G n → ℝ} (hK : 0 < K)
    (h : ∀ k t, coef k t v = coef k t w + divCoef k t u) :
    low K v ≤ 2 * (n:ℝ)^2 * (∑ y, w y ^2) + 16 * (n:ℝ)^2 * norm2 u / K := by
  have hp : (0:ℝ) < K := by exact_mod_cast hK
  calc
    _ ≤ ∑ k, (2 * spec k w + 2 * (save K (γ k) * ∑ t, divCoef k t u ^2)) := by
      refine sum_le_sum fun k _ => ?_
      have hh := save_range K (abs_gamma k)
      have he : spec k v ≤ 2 * (spec k w + ∑ t, divCoef k t u ^2) := by
        rw [spec,spec,← sum_add_distrib,Finset.mul_sum]
        exact sum_le_sum fun t _ => by rw [h]; exact square_add ..
      linarith only [mul_le_mul_of_nonneg_left he hh.1,
        mul_le_mul_of_nonneg_right hh.2.1 (spec_nn k w)]
    _ ≤ _ := by
      rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,total,mul_assoc]
      refine add_le_add (le_of_eq (by ring)) ?_
      rw [le_div_iff₀ hp]
      linarith only [div_smooth u K]

def leak (K : ℕ) (v : G n → ℝ) (u : Bool → G n → ℝ) :=
  ∑ k, ∑ t, (A K (γ k) * coef k t v) * (B K (γ k) * divCoef k t u)

theorem leakage (K : ℕ) (v : G n → ℝ) (u : Bool → G n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    -leak K v u ≤ ε * ((n:ℝ)^2 * ∑ y, v y ^2) + (K:ℝ)^4 / ε * (8 * n^2 * norm2 u) := by
  have hh (k : G n) (t : Bool) : -(A K (γ k)*coef k t v * (B K (γ k)*divCoef k t u)) ≤
      ε * coef k t v ^ 2 + (K:ℝ)^4 / ε * divCoef k t u ^2 := by
    have hg : |A K (γ k) * B K (γ k)| ≤ (K:ℝ)^2 := by
      rw [abs_mul,sq]
      exact mul_le_mul (A_le _ (abs_gamma k)) (B_le _ (abs_gamma k)) (abs_nonneg _) (by positivity)
    have hg' := pow_le_pow_left₀ (abs_nonneg _) hg 2
    rw [sq_abs,← pow_mul,show 2*2=4 by rfl] at hg'
    apply (mul_le_mul_iff_right₀ hε).mp
    rw [mul_add,← mul_assoc ε (_ / ε),mul_div_cancel₀ _ hε.ne']
    linarith only [mul_le_mul_of_nonneg_right hg' (sq_nonneg (divCoef k t u)),
      sq_nonneg (ε * coef k t v + (A K (γ k) * B K (γ k)) * divCoef k t u),
      sq_nonneg (ε * coef k t v),sq_nonneg ((A K (γ k)*B K (γ k)) * divCoef k t u)]
  have ht := sum_le_sum (s := univ) fun k _ => sum_le_sum (s := univ) fun t _ => hh k t
  simp only [sum_neg_distrib,sum_add_distrib,← Finset.mul_sum] at ht
  unfold leak
  refine ht.trans ?_
  rw [← total v]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (div_raw u) (by positivity))

end Modes
end Half
