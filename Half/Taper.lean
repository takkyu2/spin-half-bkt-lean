module

public import Half.MaxDist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! A piecewise affine annular test on a torus with exact plateau and gradient support. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


open Phase
variable {m l a K k n j r s t : ℕ} {x y z : P} {b c : Bool}


variable [NeZero a] [NeZero m] [NeZero l] {w v : ℕ} [NeZero w] [NeZero v]

set_option synthInstance.maxSize 512


open Modes (dir)

def clamp (x : ℝ) := max (-max (-x) (-1)) 0
def taper (r : ℕ) (i u : Sites m l) := clamp (5 - rad u i/(r:ℝ))

def slope (b : Bool) (φ : Sites m l → ℝ) (u : Sites m l) :=
  if b then φ (u-dir false) - φ u else φ u - φ (u-dir true)

theorem clamp_diff (x y : ℝ) : |clamp x-clamp y| ≤ |x-y| := by
  refine (abs_max_sub_max_le_abs ..).trans ?_
  rw [neg_sub_neg,abs_sub_comm]
  exact (abs_max_sub_max_le_abs ..).trans (by rw [neg_sub_neg,abs_sub_comm])

variable {i u : Sites m l}

theorem plateau (hr : 0 < r) (h : Within (4*r) u i) : taper r i u = 1 := by
  have hp : 0 < (r:ℝ) := by positivity
  have he : (rad u i:ℝ)/r ≤ 4 := (div_le_iff₀ hp).mpr (by exact_mod_cast rad_le.mpr h)
  rw [taper,clamp,max_eq_right (by linarith : -(5-(rad u i:ℝ)/r) ≤ -1)]
  norm_num

theorem far_zero (hr : 0 < r) (h : 5*r ≤ rad u i) : taper r i u = 0 := by
  have hp : 0 < (r:ℝ) := by positivity
  have he : 5 ≤ (rad u i:ℝ)/r := (le_div_iff₀ hp).mpr (by exact_mod_cast h)
  unfold taper clamp
  exact max_eq_right (by linarith [le_max_left (-(5-(rad u i:ℝ)/r)) (-1)])

omit [NeZero m] [NeZero l] in
theorem slope_abs (b : Bool) (φ : Sites m l → ℝ) (u : Sites m l) :
    |slope b φ u| = |φ u - φ (u-dir (!b))| := by
  cases b <;> simp [slope,abs_sub_comm]

theorem taper_slope (hr : 0 < r) (b : Bool) (i u : Sites m l) :
    |slope b (taper r i) u| ≤ 1/(r:ℝ) := by
  rw [slope_abs]
  refine (clamp_diff ..).trans ?_
  rw [sub_sub_sub_cancel_left,← sub_div,abs_div,abs_sub_comm,abs_of_pos (show 0 < (r:ℝ) by positivity)]
  exact div_le_div_of_nonneg_right (one_lipschitz _ _ _) (by positivity)

theorem taper_support (hr : 0 < r) (hu : slope b (taper r i) u ≠ 0) :
    4*r ≤ rad u i ∧ rad u i ≤ 5*r := by
  have ht : taper r i u ≠ taper r i (u-dir (!b)) := by
    intro h
    have he := slope_abs b (taper r i) u
    rw [h,sub_self,abs_zero,abs_eq_zero] at he
    exact hu he
  constructor
  · by_contra! hs
    have hn := near_bound (v':=i) _ _ (unit_step u (!b))
    exact ht ((plateau hr (rad_le.mp hs.le)).trans (plateau hr (rad_le.mp (by omega))).symm)
  by_contra! hs
  have hn := near_bound (v':=i) _ _ (unit_step u (!b)).symm
  exact ht ((far_zero hr hs.le).trans (far_zero hr (by omega)).symm)


end Vortex

end Sheet
end Half
