module

public import Half.Coding
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! A period-four angle, with a local tie bit for half turns. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Phase

open Real

variable {x y t s r : ℝ}


abbrev Circle := AddCircle (4:ℝ)

def turn : ℝ →+ Circle where
  toFun x := ↑x
  map_zero' := AddCircle.coe_zero _
  map_add' := AddCircle.coe_add _

theorem period : turn 4 = 0 := AddCircle.coe_period _

theorem turn_eq : turn x = turn y ↔ ∃ k : ℤ, x - y = 4 * k := by
  rw [← sub_eq_zero,← map_sub]
  change (↑(x-y) : Circle) = 0 ↔ _
  rw [AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul]
  exact exists_congr fun k => by rw [mul_comm,eq_comm]

theorem turn_zero : turn x = 0 ↔ ∃ k : ℤ, x = 4 * k := by
  simpa using (turn_eq (x:=x) (y:=0))

theorem turn_four (k : ℤ) : turn (4 * k) = 0 := turn_zero.mpr ⟨k,rfl⟩

local instance : Fact (0 < (4:ℝ)) := ⟨by norm_num⟩

def rep (u : Circle) := ((AddCircle.equivIco 4 (-2)) u).val

theorem rep_turn (u : Circle) : turn (rep u) = u :=
  (AddCircle.equivIco 4 (-2)).symm_apply_apply u

theorem rep_abs (u : Circle) : |rep u| ≤ 2 := by
  have he : -2 ≤ rep u ∧ rep u < -2+4 := ((AddCircle.equivIco 4 (-2)) u).prop
  rw [abs_le]
  constructor <;> linarith

def chord (b : Bool) (u : Circle) := if b then -rep (-u) else rep u

theorem chord_abs (b : Bool) (u : Circle) : |chord b u| ≤ 2 := by
  cases b <;> simp [chord,rep_abs]

theorem chord_turn (b : Bool) (u : Circle) : turn (chord b u) = u := by
  cases b <;> simp [chord,rep_turn]

theorem chord_rev (b : Bool) (u : Circle) : chord (!b) (-u) = -chord b u := by
  cases b <;> simp [chord]

def rad (x : ℝ) := π/2*x

def count (x : ℝ) := 2/π*x

theorem rad_count (x : ℝ) : rad (count x) = x := by
  unfold rad count; field_simp

theorem count_rad (x : ℝ) : count (rad x) = x := by
  unfold rad count; field_simp

theorem matching : turn x = turn y ↔ (↑(rad x) : Real.Angle) = ↑(rad y) := by
  rw [turn_eq,Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  exact exists_congr fun k => by
    unfold rad
    constructor
    · intro h; linear_combination (π/2) * h
    intro h
    apply mul_left_cancel₀ pi_ne_zero
    linear_combination 2*h


end Phase

end Sheet
end Half
