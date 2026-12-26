module

public import Half.Longitudinal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp

/-! A summable majorant independent of the transverse displacement. -/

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

namespace Cut

variable {l m b g d h i j : ℕ}


def decay (c : ℝ) (i : ℕ) := capV c * 125 * (1 / (i:ℝ)^(3/2:ℝ))

theorem decay_nn (hc : 0 ≤ c) (i : ℕ) : 0 ≤ decay c i := by
  have := capV_pos hc; unfold decay; positivity

theorem decay_sum (c : ℝ) : Summable (decay c) :=
  (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ)<3/2)).mul_left _

theorem from_left (hc : 0 ≤ c) (hi : 6 ≤ i) (hn : 2*i ≤ side n) (x : Coord n) :
    |gamma c n n x i| ≤ decay c i := by
  let a := Nat.sqrt (i/6)
  have ha : 0 < a := Nat.sqrt_pos.mpr (by omega)
  have hh : a^2 ≤ i/6 := by rw [sq]; exact Nat.sqrt_le _
  have hb : i/6 < (a+1)^2 := Nat.lt_succ_sqrt' _
  have hu : i ≤ (5*a)^2 := by nlinarith [Nat.div_add_mod i 6,Nat.mod_lt i (by decide : 0 < 6)]
  have h := Real.sqrt_le_sqrt (show (i:ℝ) ≤ (5*(a:ℝ))^2 by exact_mod_cast hu)
  rw [Real.sqrt_sq (by positivity)] at h
  have he : (i:ℝ)^(3/2:ℝ) ≤ 125*(a:ℝ)^3 := by
    rw [Real.rpow_div_two_eq_sqrt 3 (by positivity),show (3:ℝ)=↑(3:ℕ) by norm_num,
      Real.rpow_natCast]
    exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 3).trans_eq (by ring)
  refine (quantum_bound hc ha (by omega : 6*a^2 ≤ i) (by omega) x).trans ?_
  have hi' : 0 < (i:ℝ) := by positivity
  have hh' := capV_pos hc
  rw [decay]
  field_simp
  linarith only [he]

theorem either_side (hc : 0 ≤ c) (hi : 6 ≤ i) (hj : i ≤ side n - 6) (x : Coord n) :
    |gamma c n n x i| ≤ decay c i + decay c (side n-i) := by
  rcases le_total (2*i) (side n) with h|h
  · exact (from_left hc hi h x).trans (le_add_of_nonneg_right (decay_nn hc _))
  rw [← mirror hc (by omega : 0 < i) (by omega)]
  exact (from_left hc (by omega) (by omega) x).trans (le_add_of_nonneg_left (decay_nn hc _))

end Cut


end Clock
end Half
