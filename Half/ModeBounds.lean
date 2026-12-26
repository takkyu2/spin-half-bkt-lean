module

public import Half.Scales
public import Half.FourMoment
public import Half.ModeFlip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact weighted sums over the square and the spin-wave constant. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half



namespace Modes

open scoped ComplexConjugate

variable {n K : ℕ} {x : ℝ}

variable [NeZero n]


def I₀ (n K : ℕ) [NeZero n] := ∑ k : G n, filterW K (γ k ^ 2)
def I₂ (n K : ℕ) [NeZero n] := ∑ k : G n, γ k ^ 2 * filterW K (γ k ^ 2)

theorem I₀_nn (n K : ℕ) [NeZero n] : 0 ≤ I₀ n K :=
  sum_nonneg fun _ _ => filter_nn ..

theorem I₂_nn (n K : ℕ) [NeZero n] : 0 ≤ I₂ n K :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (filter_nn ..)

theorem sum_U (h : Even n) (K : ℕ) :
    ∑ k : G n, U K (γ k) = I₀ n K / 8 := by
  rw [sym_filter h (U K),I₀,Finset.sum_div]
  refine sum_congr rfl fun k _ => ?_
  simp only [U,neg_sq]
  ring

theorem sum_axis_U (h : Even n) (K : ℕ) (b : Bool) :
    ∑ k : G n, axis k b * U K (γ k) = I₂ n K / 8 := by
  rw [axis_filter b (U K),sym_filter h (fun x => x * U K x),I₂,Finset.sum_div]
  refine sum_congr rfl fun k _ => ?_
  simp only [U,neg_sq]
  ring

theorem sum_V (h : Even n) (K : ℕ) :
    ∑ k : G n, 2 * (1 - γ k) * V K (γ k) = (I₀ n K + I₂ n K) / 4 := by
  rw [sym_filter h (fun x => 2 * (1-x) * V K x),I₀,I₂,← sum_add_distrib,Finset.sum_div]
  refine sum_congr rfl fun k _ => ?_
  simp only [mul_assoc (2:ℝ),V_id,U,neg_sq]
  ring

theorem spin_wave (h : 4*K < n) : I₀ n K + I₂ n K ≤ (39/20) * (n:ℝ)^2 := by
  rw [I₀,I₂,← sum_add_distrib]
  calc
    _ ≤ ∑ k : G n, (1+γ k ^2) * poly K (γ k ^2) := by
      refine sum_le_sum fun k _ => ?_
      rw [add_mul,one_mul,← one_add_mul,← one_add_mul]
      exact mul_le_mul_of_nonneg_left (majorant K (sq_nonneg _) (range_sq (abs_gamma k)))
        (by positivity)
    _ = (∑ j ∈ range K, term j) * (n:ℝ)^2 := by
      simp only [poly,Finset.mul_sum,Finset.sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      have ha := mem_range.mp hj
      calc
        _ = a j * ((∑ k : G n, (γ k^2)^j) + (∑ k : G n, (γ k^2)^(j+1))) := by
          rw [← sum_add_distrib,Finset.mul_sum]
          exact sum_congr rfl fun k _ => by rw [pow_succ]; ring
        _ = _ := by rw [moment j (by omega),moment (j+1) (by omega),term]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (series K) (sq_nonneg _)

end Modes
end Half
