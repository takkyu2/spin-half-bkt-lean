module

public import Half.Invariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Identification of the measured law with a mixture of Pauli measurements. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet

open Matrix NormedSpace Polar
open scoped Matrix

variable {n p k a m l : ℕ} {r : ℝ}

open Clock (Ribbon TM Web price bill hRoll vRoll)

open Modes hiding R

variable [NeZero a] [NeZero m] [NeZero l]

set_option synthInstance.maxSize 512

variable {U : Type} [Fintype U] [Nonempty U] {w q j : ℕ} [NeZero w] [NeZero q] [NeZero j]

open Form Cylinder

variable (hr : Ready r a) (g : a*l ≤ side p) {c d t : ℝ}

open Modes (R)

variable (h : side n = a*m) (e : side p = a*l)


abbrev Flags (a m l : ℕ) [NeZero a] := Grid (ColorMap a) m l

def colour (M : Flags a m l) (x : Rect n p) : Bool :=
  let u := (tiled h e).symm x
  (M u.1.1 u.1.2).val u.2

def readout (M : Flags a m l) (u : Grid U m l) (i : State (Rect n p)) :
    Panel a U m l := fun x y => ((M x y,i ∘ cell h e (x,y)),u x y)

def decode (U : Type) : Flags a m l × Grid U m l × State (Rect n p) ≃ Panel a U m l where
  toFun z := readout h e z.1 z.2.1 z.2.2
  invFun z := (fun x y => (z x y).1.1,fun x y => (z x y).2,fun v =>
    let u := (tiled h e).symm v
    (z u.1.1 u.1.2).1.2 u.2)
  left_inv z := by
    refine Prod.ext rfl ?_
    refine Prod.ext rfl ?_
    funext v
    change z.2.2 (tiled h e ((tiled h e).symm v)) = z.2.2 v
    rw [Equiv.apply_symm_apply]
  right_inv z := by
    funext x y
    refine Prod.ext ?_ rfl
    refine Prod.ext rfl ?_
    funext v
    have hh : (tiled h e).symm (cell h e (x,y) v) = ((x,y),v) :=
      Equiv.symm_apply_apply _ _
    simp only [readout,Function.comp_apply,hh]

theorem colour_at (M : Flags a m l) (x : Modes.R m l) (y : G a) :
    colour h e M (cell h e x y) = (M x.1 x.2).val y := by
  change (M ((tiled h e).symm (tiled h e (x,y))).1.1
    ((tiled h e).symm (tiled h e (x,y))).1.2).val ((tiled h e).symm (tiled h e (x,y))).2 = _
  rw [Equiv.symm_apply_apply]

theorem fair (M : Flags a m l) (x : Modes.R m l) :
    Balanced (colour h e M) (cell h e x) := by
  intro b
  simp only [select,colour_at]
  exact (M x.1 x.2).prop _

omit [Nonempty U] [Fintype U] in
theorem component_read (M : Flags a m l) (u : Grid U m l) (i : State (Rect n p))
    (x : Modes.R m l) (b : Bool) :
    value (readout h e M u i x.1 x.2).1 b = component (colour h e M) (cell h e x) b i := by
  rw [component_eq]
  simp only [select,colour_at]
  rfl

omit [Nonempty U] [Fintype U] in
theorem wall_read (M : Flags a m l) (u : Grid U m l) (i : State (Rect n p)) :
    wall h p (data (readout h e M u i)) = fun x => detector (colour h e M x) (i x) := by
  funext x
  obtain ⟨⟨z,y⟩,rfl⟩ := (tiled h e).surjective x
  change wall h p _ (cell h e z y) = detector (colour h e M (cell h e z y)) _
  rw [wall_cell h e,colour_at]
  rfl

end Sheet
end Half
