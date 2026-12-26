module

public import Half.CylinderChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! The normalized twisted to untwisted ratio changes by at most a controlled additive error. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Trim

variable {t n p h i j k d u v w : ℕ} {x y r : ℝ}


open Real (exp)

theorem ratio_control {u v a b ε : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hu : |u-v| ≤ ε)
    (hv : |a-b| ≤ ε) (h : v/b ≤ ε) (he : ε ≤ 1) : u/a ≤ 3*ε := by
  have hp := (abs_nonneg _).trans hu
  rw [div_le_iff₀ (by linarith : 0 < b)] at h
  rw [div_le_iff₀ (by linarith : 0 < a)]
  have h₁ := (abs_le.mp hu).2
  have h₂ := (abs_le.mp hv).1
  linarith only [h,h₁,mul_le_mul_of_nonneg_left h₂ hp,
    mul_le_mul_of_nonneg_left he hp,mul_le_mul_of_nonneg_left ha hp]

theorem ratio_change (hr : 0 ≤ r) (ht : Even (side t)) (hn : Even (side n))
    (hu : side u = 2*side t) (he : side n = 2*side t+d)
    (hk : k*d ≤ side t) (hp : side p ≤ 4*side t)
    (hy : 0 < k) (hx : 2*exp (32*r) ≤ k*x) (hx' : x ≤ 1)
    (hh : boxZ 0 (2*r) u p (Real.pi/2) 0 / freeZ 0 (2*r) u p ≤ x) :
    boxZ 0 (2*r) n p (Real.pi/2) 0 / freeZ 0 (2*r) n p ≤ 3*x := by
  have hb (b) : |normalized r n p b - normalized r u p b| ≤ x :=
    (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hy : (0:ℝ) < k)).mp
      ((cylinder_change hr ht hn hu he hk hp b).trans hx)
  rw [← norm_ratio hr] at hh ⊢
  exact ratio_control (norm_lower hr n p) (norm_lower hr u p) (hb true) (hb false) hh hx'

end Trim
end Half
