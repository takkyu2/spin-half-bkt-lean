module

public import Half.TraceChange
public import Half.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! A modulus of continuity in the period of rectangles at bounded aspect, also for the quarter twist. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Trim

variable {t n p h i j k d u v w : ℕ} {x y r : ℝ}


open Cylinder Sheet
open Polar (angle)
open Real (exp)

def normalized (r : ℝ) (n p : ℕ) (b : Bool) :=
  boxZ 0 (2*r) n p (angle b) 0 / bulk (2*r) p ^ side n

theorem norm_lower (hr : 0 ≤ r) (n p : ℕ) :
    1 ≤ normalized r n p false := by
  have hp : 0 ≤ 2*r := by positivity
  rw [normalized,le_div_iff₀ (pow_pos (bulk_pos hp _) _),one_mul]
  exact Cylinder.floor hp n p

theorem norm_upper (hr : 0 ≤ r) (he : side p ≤ 4*side n) :
    normalized r n p false ≤ exp (32*r) := by
  have hp : 0 ≤ 2*r := by positivity
  rw [normalized,div_le_iff₀ (pow_pos (bulk_pos hp _) _)]
  apply le_trans (Cylinder.price hp n p)
  apply mul_le_mul_of_nonneg_right _ (pow_pos (bulk_pos hp _) _).le
  apply Real.exp_le_exp.mpr
  refine (rent_le hr n p).trans ?_
  rw [div_le_iff₀ (side_pos _)]
  have ht : (side p:ℝ) ≤ 4*side n := by exact_mod_cast he
  linarith only [mul_le_mul_of_nonneg_left ht hr]

theorem cylinder_change (hr : 0 ≤ r) (ht : Even (side t)) (hn : Even (side n))
    (hu : side u = 2*side t) (he : side n = 2*side t+d)
    (hk : k*d ≤ side t) (hp : side p ≤ 4*side t) (b : Bool) :
    k * |normalized r n p b - normalized r u p b| ≤ 2*exp (32*r) := by
  let R := bulk (2*r) p
  have hh : (k:ℝ) * |normalized r n p b - normalized r u p b| ≤
      normalized r t p false + normalized r (twice n) p false := by
    refine le_of_tendsto_of_tendsto'
      (((((total_limit hr n p b).div_const (R ^ side n)).sub
        ((total_limit hr u p b).div_const (R ^ side u))).abs).const_mul (k:ℝ))
      (((bare_limit hr t p).div_const (R ^ side t)).add
        ((bare_limit hr (twice n) p).div_const (R ^ side (twice n)))) ?_
    intro i
    rw [hu,side_twice]
    exact trace_width (bare_symm p i r) (hol_orth p i b) ht hn he hk R
  rw [two_mul]
  exact hh.trans (add_le_add (norm_upper hr hp) (norm_upper hr (by rw [side_twice]; omega)))

theorem norm_ratio (hr : 0 ≤ r) (n p : ℕ) :
    normalized r n p true / normalized r n p false =
      boxZ 0 (2*r) n p (Real.pi/2) 0 / freeZ 0 (2*r) n p := by
  rw [normalized,normalized,div_div_div_cancel_right₀
    (pow_pos (bulk_pos (show 0 ≤ 2*r by positivity) _) _).ne']
  rfl

end Trim
end Half
