module

public import Half.Turns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Quarter-turn covariance including the zero-vector locus. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Phase

open Real

variable {x y t s r : ℝ}


abbrev V := Bool → ℝ

def disk (u : V) : ℂ := ⟨u false,u true⟩
def len (u : V) : ℝ := ‖disk u‖
def ref (u : V) (i : ZMod 4) : ℝ :=
  if disk u = 0 then i.val else count (disk u).arg
def heading (u : V) (i : ZMod 4) := turn (ref u i)

variable (u v : V) (i j : ZMod 4)

theorem len_sq : len u ^ 2 = (u false)^2 + (u true)^2 := by
  rw [len,Complex.sq_norm,Complex.normSq_apply]
  simp [disk,sq]

theorem cos_ref : len u * cos (rad (ref u i)) = u false := by
  change len u * _ = (disk u).re
  unfold ref len
  split
  · simp [*]
  rw [rad_count,Complex.norm_mul_cos_arg]

theorem sin_ref : len u * sin (rad (ref u i)) = u true := by
  change len u * _ = (disk u).im
  unfold ref len
  split
  · simp [*]
  rw [rad_count,Complex.norm_mul_sin_arg]

def quarterV (u : V) (b : Bool) : ℝ := if b then u false else -u true

theorem rotate_ref : heading (quarterV u) (i+1) = heading u i + turn 1 := by
  have hd : disk (quarterV u) = Complex.I * disk u := by
    apply Complex.ext <;> simp [quarterV,disk]
  unfold heading ref
  rw [hd,← map_add]
  by_cases h : disk u = 0
  · simp only [h,mul_zero,ite_true]
    revert i
    have he : ∀ i : ZMod 4, (i+1).val = i.val+1 ∨ (i+1).val = 0 ∧ i.val = 3 := by decide
    intro i
    rcases he i with hi|⟨hi,hj⟩
    · simp [hi]
    rw [hi,hj,turn_eq]
    exact ⟨-1,by norm_num⟩
  rw [ite_eq_right (mul_ne_zero Complex.I_ne_zero h),ite_eq_right h,matching,rad_count,
    show rad (count (disk u).arg+1) = π/2 + (disk u).arg by
      unfold rad count; field_simp; ring]
  rw [Complex.arg_mul_coe_angle Complex.I_ne_zero h,Complex.arg_I,Real.Angle.coe_add]

def inc (u v : V) (i j : ZMod 4) (b : Bool) :=
  chord b (heading v j - heading u i)

theorem inc_match (b : Bool) :
    (↑(rad (inc u v i j b)) : Real.Angle) = ↑(rad (ref v j)-rad (ref u i)) := by
  rw [show rad (ref v j)-rad (ref u i) = rad (ref v j-ref u i) by unfold rad; ring,
    ← matching,inc,chord_turn,map_sub]
  rfl


end Phase

end Sheet
end Half
