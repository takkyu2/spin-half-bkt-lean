module

public import Half.PowerChange
public import Half.TestPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Uniform two-sided continuity in the even width for traces with any orthogonal insertion. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Trim

variable {t n p h i j k d u v w : ℕ} {x y r : ℝ}


theorem change_abs (ht : Even t) (hn : Even n) (he : n = 2*t+d) (hk : k*d ≤ t) (x : ℝ) :
    k * |x^n - x^(2*t)| ≤ x^t + x^(2*n) := by
  rw [← ht.pow_abs x,← hn.pow_abs x,← (even_two_mul t).pow_abs x,← (even_two_mul n).pow_abs x]
  rcases le_total |x| 1 with h|h
  · have hu := pow_le_pow_of_le_one (abs_nonneg x) h (show 2*t ≤ n by omega)
    rw [abs_of_nonpos (sub_nonpos.mpr hu),neg_sub,he]
    exact (decreasing (abs_nonneg _) h hk).trans (le_add_of_nonneg_right (by positivity))
  have hu := pow_le_pow_right₀ h (show 2*t ≤ n by omega)
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  exact (increasing h he (hk.trans (by omega))).trans (le_add_of_nonneg_left (by positivity))

open Form Matrix
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {A T : Mat I ℝ}

theorem unit_read (ha : Aᵀ*A = 1) (v : I → ℝ) (hv : size v = 1) :
    |read v A v| ≤ 1 := by
  have hh : Bdd A 1 := by
    apply bound zero_lt_one
    intro u
    rw [size,dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,ha,one_mulVec,one_pow,one_mul]
    exact le_rfl
  have ht := hh.ab v v
  rw [hv,abs_mul,abs_of_pos two_pos] at ht
  linarith

theorem trace_width (hT : T.IsSymm) (ha : Aᵀ*A = 1) (ht : Even t) (hn : Even n)
    (he : n = 2*t+d) (hk : k*d ≤ t) (r : ℝ) :
    k * |(T^n*A).trace/r^n - (T^(2*t)*A).trace/r^(2*t)| ≤
      (T^t).trace/r^t + (T^(2*n)).trace/r^(2*n) := by
  let f := frame hT
  rw [f.tr_mul,f.tr_mul,f.tr,f.tr,sum_div,sum_div,sum_div,sum_div,← sum_sub_distrib,
    ← sum_add_distrib]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_div_right_comm,mul_div_right_comm,← sub_mul,abs_mul,← mul_assoc]
  have hh := unit_read ha _ (f.unit j)
  exact le_trans (mul_le_of_le_one_right (by positivity) hh)
    (by simpa only [div_pow] using change_abs ht hn he hk (f.eig j/r))

end Trim
end Half
