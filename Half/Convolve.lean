module

public import Half.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A finite convolution supplies the infrared majorant without an infinite series. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half



namespace Modes

open scoped ComplexConjugate

variable {n K : ℕ} {x : ℝ}


theorem convolution (j : ℕ) : ∑ p ∈ antidiagonal j, a p.1 * a p.2 = 1 := by
  induction j with
  | zero => simp [a]
  | succ j ih =>
    apply mul_left_cancel₀ (show (j:ℝ)+1 ≠ 0 by positivity)
    calc
      _ = (∑ p ∈ antidiagonal (j+1), (p.1:ℝ) * a p.1 * a p.2) +
          (∑ p ∈ antidiagonal (j+1), a p.1 * ((p.2:ℝ) * a p.2)) := by
        rw [Finset.mul_sum,← sum_add_distrib]
        refine sum_congr rfl fun p hp => ?_
        have he : (p.1:ℝ)+p.2 = (j:ℝ)+1 := by exact_mod_cast (mem_antidiagonal.mp hp)
        rw [← he]; ring
      _ = (j+1:ℝ) * ∑ p ∈ antidiagonal j, a p.1 * a p.2 := by
        rw [Finset.Nat.sum_antidiagonal_succ,Finset.Nat.sum_antidiagonal_succ']
        simp only [Nat.cast_zero,zero_mul,mul_zero,zero_add,Nat.cast_add,Nat.cast_one,rec_a,
          ← sum_add_distrib,Finset.mul_sum]
        refine sum_congr rfl fun p hp => ?_
        have he : (p.1:ℝ)+p.2 = (j:ℝ) := by exact_mod_cast (mem_antidiagonal.mp hp)
        rw [← he]; ring
      _ = _ := by rw [ih]

def poly (K : ℕ) (t : ℝ) := ∑ j ∈ range K, a j * t^j

theorem poly_nn (K : ℕ) (h : 0 ≤ x) : 0 ≤ poly K x :=
  sum_nonneg fun j _ => mul_nonneg (a_pos j).le (by positivity)

theorem triangle (K : ℕ) (h : 0 ≤ x) : ∑ j ∈ range K, x^j ≤ poly K x ^ 2 := by
  let f (i j : ℕ) := a i * x^i * (a j * x^j)
  have he (j : ℕ) : x^j = ∑ p ∈ antidiagonal j, f p.1 p.2 := by
    rw [← one_mul (x^j),← convolution j,Finset.sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [← mem_antidiagonal.mp hp,pow_add,mul_mul_mul_comm]
  calc
    _ = ∑ j ∈ range K, ∑ i ∈ range (j+1), f i (j-i) := by
      exact sum_congr rfl fun j _ => (he j).trans (Finset.Nat.sum_antidiagonal_eq_sum_range_succ f j)
    _ ≤ _ := by
      rw [sum_range_diag_flip K f,poly,sq,Finset.sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le K i))
        fun j _ _ => mul_nonneg (mul_nonneg (a_pos i).le (by positivity))
          (mul_nonneg (a_pos j).le (by positivity))

def filterW (K : ℕ) (t : ℝ) := (1-t^K)^2 / Real.sqrt (1-t)

theorem majorant (K : ℕ) (h : 0 ≤ x) (k : x ≤ 1) : filterW K x ≤ poly K x := by
  rcases k.eq_or_lt with e|e
  · subst x; simpa [filterW] using poly_nn K zero_le_one
  have hp : 0 < 1-x := sub_pos.mpr e
  have ha : 0 ≤ 1 - x^K := sub_nonneg.mpr (pow_le_one₀ h k)
  have hb : 1 - x^K ≤ 1 := sub_le_self _ (by positivity)
  have hh := mul_le_mul_of_nonneg_left (triangle K h) hp.le
  rw [show 1-x = -(x-1) by ring,neg_mul, mul_comm (x-1) (∑ j ∈ range K, x^j),geom_sum_mul] at hh
  rw [filterW,div_le_iff₀ (Real.sqrt_pos.mpr hp)]
  apply le_of_sq_le_sq _ (mul_nonneg (poly_nn K h) (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt hp.le,← pow_mul]
  have ht := pow_le_pow_of_le_one ha hb (show 1 ≤ 2*2 by decide)
  rw [pow_one] at ht
  linarith

end Modes
end Half
