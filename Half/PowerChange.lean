module

public import Half.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Control the change of a scalar power when a small number of columns is added. Both ends are charged, so no spectral-radius limit is needed. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Trim

variable {t n p h i j k d u v w : ℕ} {x y r : ℝ}


theorem decreasing (hx : 0 ≤ x) (hu : x ≤ 1) (h : k*d ≤ t) :
    k * (x^(2*t) - x^(2*t+d)) ≤ x^t := by
  have he : (t:ℝ) * x^t * (1-x) ≤ 1 := by
    have hh : (t:ℝ) * x^t ≤ ∑ i ∈ range t, x^i := by
      rw [← nsmul_eq_mul,← card_range t,← sum_const,card_range]
      exact sum_le_sum fun i hi => pow_le_pow_of_le_one hx hu (mem_range.mp hi).le
    exact (mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hu)).trans
      ((geom_sum_mul_neg ..).le.trans (sub_le_self _ (by positivity)))
  have hd : 1-x^d ≤ d*(1-x) := by
    have hh := one_add_mul_le_pow (show -2 ≤ x-1 by linarith) d
    rw [add_sub_cancel] at hh
    linarith
  have hk : (k:ℝ)*d ≤ t := by exact_mod_cast h
  calc
    _ = (k:ℝ) * x^(2*t) * (1-x^d) := by rw [pow_add]; ring
    _ ≤ (k:ℝ) * x^(2*t) * (d*(1-x)) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = x^t * ((k:ℝ)*d*(x^t*(1-x))) := by rw [two_mul,pow_add]; ring
    _ ≤ x^t * (t*(x^t*(1-x))) := by gcongr
    _ ≤ _ := by rw [← mul_assoc (t:ℝ)]; exact mul_le_of_le_one_right (by positivity) he

theorem increasing (hx : 1 ≤ x) (he : n = u+d) (h : k*d ≤ n) :
    k * (x^n - x^u) ≤ x^(2*n) := by
  have hp : 0 ≤ x := zero_le_one.trans hx
  have hh : x^n - x^u ≤ d*(x^n*(x-1)) := by
    rw [show x^n - x^u = x^u * (x^d-1) by rw [he,pow_add]; ring,← geom_sum_mul,
      ← mul_assoc,mul_sum]
    have ht : (∑ i ∈ range d, x^u*x^i) ≤ ∑ _ ∈ range d, x^n :=
      sum_le_sum fun i hi => by rw [← pow_add]; exact pow_le_pow_right₀ hx (by have := mem_range.mp hi; omega)
    rw [sum_const,card_range,nsmul_eq_mul] at ht
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ht (by linarith)
  have hi := one_add_mul_le_pow (show -2 ≤ x-1 by linarith) n
  rw [add_sub_cancel] at hi
  have hk : (k:ℝ)*d ≤ n := by exact_mod_cast h
  calc
    _ ≤ (k:ℝ)*(d*(x^n*(x-1))) := by gcongr
    _ = x^n*((k:ℝ)*d*(x-1)) := by ring
    _ ≤ x^n*((n:ℝ)*(x-1)) := by gcongr
    _ ≤ x^n*x^n := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by rw [two_mul,pow_add]

end Trim
end Half
