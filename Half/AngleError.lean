module

public import Half.CutoffForm
public import Half.PolarError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Second-order expansion of the measured angle, with the exceptional term at the initial point only. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Phase

open Real

variable {x y t s r : ℝ}


variable (u v : V) (i j : ZMod 4) (b : Bool)

theorem regular_approx (hu : unitBox u) (hh : ¬ norm2 u ≤ 1/100000) :
    len u ^ 2 * approx u v = 2/π * wedge u v := by
  have hd : denom u = len u ^ 2 := by
    rw [denom,cut_id (hu _),cut_id (hu _),len_sq,max_eq_left]
    simp only [norm2,Fintype.sum_bool] at hh
    linarith
  have ht := denom_pos u
  rw [hd] at ht
  simp only [approx,Fintype.sum_bool,wedge,slope,scaleV,Polar.sign,Bool.not_true,
    Bool.not_false,cut_id (hu _),hd,ite_true,Bool.false_eq_true,ite_false]
  have hl : len u ≠ 0 := fun h => by simp [h] at ht
  field_simp
  ring

theorem angle_error (hu : unitBox u) (hv : unitBox v) :
    |inc u v i j b-approx u v| ≤ 10^8 * (gap u v + Mass.bit (norm2 u ≤ 1/100000)) := by
  unfold Mass.bit
  split
  · exact (abs_sub ..).trans (by linarith [inc_abs u v i j b,approx_abs u v hu hv,gap_nn u v])
  rename_i hh
  have ht := wedge_error u v i j b
  rw [← regular_approx u v hu hh,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)] at ht
  have he : 1/100000 ≤ len u ^2 := by
    rw [len_sq]; simp only [norm2,Fintype.sum_bool] at hh; linarith
  linarith [mul_le_mul_of_nonneg_right he (abs_nonneg (inc u v i j b-approx u v)),gap_nn u v]

variable {a : ℕ} [NeZero a]

theorem unit_value (z : Data a) : unitBox (value z) :=
  fun c => (value_bound z c).trans (by norm_num)

theorem rotate_vector (z : Data a) : value (rotateData a z) = quarterV (value z) := by
  funext b
  cases b
  · simpa [quarterV,Polar.sign] using rotate_value z true
  simpa [quarterV,Polar.sign] using rotate_value z false


end Phase

end Sheet
end Half
