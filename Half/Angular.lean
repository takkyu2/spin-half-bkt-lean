module

public import Half.ReadNode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! The measured horizontal angle is an odd, local observable with a quadratic price. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Phase

open Real

variable {x y t s r : ℝ}


open Modes hiding R
variable {a m l : ℕ} [NeZero a] [NeZero m] [NeZero l] {X : Type}


def meter (a : ℕ) [NeZero a] (X : Type) : Sensor a 2 (Aux X) where
  left := along false (Equiv.refl _)
  top := (along true (Equiv.refl _)).symm
  commute := along_commute (fun _ => rfl)
  read y z := see false (z 0 y) (z 1 y)
  skew := by
    intro l _ y z
    rw [see,read_mirror,read_mirror,show rev (0:ZMod 2) = 1 by decide,
      show rev (1:ZMod 2) = 0 by decide,jump_reflect]
    rfl
  even := by
    intro l _ y z
    rw [see,read_up,read_up]
    exact jump_perp false _ _
  slide := @fun _ _ _ _ _ => rfl
  trim := @fun _ _ _ _ _ _ _ _ _ _ _ => rfl

omit [NeZero m] [NeZero l] in
theorem modelled : Box.Modelled
    (Sensor.stepAt (a:=a) (U:=Aux X) (m:=m) (l:=l) (see false)) slope := by
  intro z i
  let x := z i.1 i.2
  let y := z (i.1+1) i.2
  have he := angle_error _ _ x.2.1.1 y.2.1.1 (tie false (read x) (read y))
    (unit_value x.1) (unit_value y.1)
  simp only [Sensor.stepAt,Box.tangent,delta,fieldAt,dir,Bool.false_eq_true,ite_false,
    Prod.fst_add,Prod.snd_add,add_zero,dimSite]
  exact he

theorem fine : (meter a X).Fine (see false) :=
  ⟨fun _ _ => rfl, slope, slope_smooth, modelled⟩

theorem pressure [Fintype X] [Nonempty X] (hr : Ready r a) (hc : cold r a) :
    (meter a X).Long hr a (Sensor.firstHeight a) (Sensor.headroom r) (2*Sensor.coefficient r) :=
  fine.long hr hc


end Phase

end Sheet
end Half
