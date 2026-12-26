module

public import Half.Directions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Uniform smoothness of the regularized angular derivative. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Phase

open Real

variable {x y t s r : ℝ}


variable (b : Bool) (u v : V)

def slope (b : Bool) : Box.Map := fun u => (2/π*Polar.sign b) * scaleV b u

theorem multiplier : |2/π*Polar.sign b| ≤ 1 := by
  have ht := (div_le_one pi_pos).mpr (show 2 ≤ π by linarith [pi_gt_three])
  cases b <;> simpa [Polar.sign,abs_of_pos (by positivity : 0 < 2/π)] using ht

theorem slope_abs : |slope b u| ≤ 100000 := by
  rw [slope,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (multiplier b)).trans (scale_bound _ _)

theorem slope_smooth : Box.Smooth (slope b) := by
  refine ⟨fun u => (slope_abs ..).trans (by norm_num),?_⟩
  intro u v
  rw [slope,slope,← mul_sub,mul_pow]
  have hh : (2/π*Polar.sign b)^2 ≤ 1 := by
    simpa only [sq_abs] using pow_le_one₀ (abs_nonneg _) (multiplier b) (n:=2)
  exact (mul_le_of_le_one_left (sq_nonneg _) hh).trans (scale_diff u v b)

def unitBox (u : V) := ∀ b, |u b| ≤ 1

def approx (u v : V) := ∑ b, (u b-v b)*slope b u

theorem approx_abs (hu : unitBox u) (hv : unitBox v) : |approx u v| ≤ 400000 := by
  have hh (b) : |(u b-v b)*slope b u| ≤ 200000 := by
    rw [abs_mul]
    exact le_trans (mul_le_mul ((abs_sub ..).trans (add_le_add (hu _) (hv _)))
      (slope_abs ..) (abs_nonneg _) (by norm_num)) (by norm_num)
  rw [approx,Fintype.sum_bool]
  exact (abs_add_le ..).trans (by linarith [hh false,hh true])


end Phase

end Sheet
end Half
