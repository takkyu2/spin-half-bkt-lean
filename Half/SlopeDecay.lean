module

public import Half.CrossKubo
public import Half.RadiusSum
public import Half.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Conversion of a massive spin bound into a summable current envelope. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Kubo

open Matrix NormedSpace
open scoped Matrix.Norms.Operator
variable {n k : ℕ} {b c q r : ℝ}


variable {C : ℝ}

def scale (b r C : ℝ) := (b/2 * (timeCost 0 (b/2) * (2*C)))^2 * Real.exp r

theorem scale_nn (b r C : ℝ) : 0 ≤ scale b r C := by unfold scale; positivity

theorem far_exp (h : ∀ (n : ℕ) (z : Site n),
    green b z ≤ C * Real.exp (-r * R z)) (hC : 0 < C) (hr : 0 < r) (k n : ℕ) :
    Far 0 n (b/2) k (2*C*Real.exp (-r*k)) := by
  intro z hz
  rw [show b/2 = b*(1/2) by ring,G_equal,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (h n z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
  exact mul_le_mul_of_nonpos_left (by exact_mod_cast hz) (neg_nonpos.mpr hr.le)

theorem decay_product (x y : Coord n) (hr : 0 < r) :
    (b/2 * (timeCost 0 (b/2) * (2*C*Real.exp (-r*radius x y))))^2 ≤
      scale b r C * Real.exp (-r * rad x) * moment r 0 (rad y) := by
  rw [scale,moment,pow_zero,one_mul]
  have he : (rad x:ℝ) + rad y ≤ 2*(radius x y:ℝ) + 1 := by
    exact_mod_cast (show rad x + rad y ≤ 2*radius x y + 1 by unfold radius; omega)
  rw [← mul_assoc (timeCost _ _) (2*C),← mul_assoc (b/2),mul_pow _ (Real.exp _),
    mul_assoc _ (Real.exp r),mul_assoc _ (_ * Real.exp _),
    sq (Real.exp _),← Real.exp_add,← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left he hr.le])

theorem force_one (e : Bond n) (c : ℝ) :
    force 0 c (Clock.needle e) = c • current 0 (tip e) e.1 := by
  simp [force,Clock.needle,ite_smul]

theorem disjoint (x y : Coord n) (hx : 0 < rad x) (e : Bond n) :
    Clock.needle ((0,0),true) e = 0 ∨ Clock.needle ((x,y),true) e = 0 := by
  have he : x ≠ 0 := by intro h; simp [h,rad] at hx
  by_cases h : e = ((0,0),true)
  · right
    simp [Clock.needle,h,Ne.symm he]
  left; simp [Clock.needle,h]

end Kubo
end Half
