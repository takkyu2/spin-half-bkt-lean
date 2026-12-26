module

public import Half.Turns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Local half-edge bits resolve antipodal ties equivariantly. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Phase

open Real

variable {x y t s r : ℝ}


abbrev Bits := Bool × Bool
abbrev Ports := Bool → Bits
abbrev Tag := ZMod 4 × Ports
abbrev Node := Circle × Ports

def invert : Equiv.Perm Bits :=
  ⟨fun p => (p.2,!p.1),fun p => (!p.2,p.1),by intro p; simp,by intro p; simp⟩

def flip (d : Bool) : Equiv.Perm Ports :=
  Equiv.piCongrRight fun b => if b = d then invert else Equiv.refl _

def pivot : Equiv.Perm Ports :=
  ⟨fun p b => p (!b),fun p b => p (!b),by intro p; simp,by intro p; simp⟩

def back (d : Bool) : Equiv.Perm Tag := (Equiv.refl _).prodCongr (flip d)
def quarterTag : Equiv.Perm Tag := (Equiv.addRight 1).prodCongr (Equiv.refl _)
def switch : Equiv.Perm Tag := (Equiv.refl _).prodCongr pivot

def rise (u : Circle) (x : Node) : Node := (x.1+u,x.2)
def reflect (d : Bool) (x : Node) : Node := (x.1,flip d x.2)
def swap (x : Node) : Node := (x.1,pivot x.2)

theorem back_commute : Function.Commute (back false).symm (back true) := by
  intro x
  refine Prod.ext rfl ?_
  funext b
  cases b <;> rfl

def tie (d : Bool) (x y : Node) := (x.2 d).2 ^^ (y.2 d).1

def jump (d : Bool) (x y : Node) := chord (tie d x y) (y.1-x.1)

variable (d : Bool) (x y : Node)

theorem jump_abs : |jump d x y| ≤ 2 := chord_abs ..

theorem jump_turn : turn (jump d x y) = y.1-x.1 := chord_turn ..

theorem jump_rise (u : Circle) : jump d (rise u x) (rise u y) = jump d x y := by
  simp [jump,rise,tie]

theorem jump_reflect :
    jump d (reflect d y) (reflect d x) = -jump d x y := by
  have he : tie d (reflect d y) (reflect d x) = !tie d x y := by
    have h (a b : Bool) : ((!a) ^^ b) = !(b ^^ a) := by cases a <;> cases b <;> rfl
    cases d <;> exact h _ _
  rw [jump,he,jump]
  change chord _ (x.1-y.1) = _
  rw [← neg_sub y.1 x.1,chord_rev]

theorem jump_perp : jump d (reflect (!d) x) (reflect (!d) y) = jump d x y := by
  cases d <;> rfl

theorem jump_swap : jump d (swap x) (swap y) = jump (!d) x y := rfl


end Phase

end Sheet
end Half
