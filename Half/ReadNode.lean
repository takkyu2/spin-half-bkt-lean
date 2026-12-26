module

public import Half.AngleError
public import Half.Ports
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Node-level description of all four geometric operations on the measured lattice. -/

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


abbrev Aux (X : Type) := Tag × X

def along (d : Bool) (σ : Equiv.Perm X) := (back d).prodCongr σ
def clock (X : Type) := quarterTag.prodCongr (Equiv.refl X)
def pivoted (σ : Equiv.Perm X) := switch.prodCongr σ

theorem along_commute {σ τ : Equiv.Perm X} (h : Function.Commute σ.symm τ) :
    Function.Commute (along false σ).symm (along true τ) :=
  fun u => Prod.ext (back_commute u.1) (h u.2)

def read (z : Tile a (Aux X)) : Node := (heading (value z.1) z.2.1.1,z.2.1.2)

def see (d : Bool) (x y : Tile a (Aux X)) := jump d (read x) (read y)

theorem read_spin (z : Tile a (Aux X)) :
    read (spinTile a (clock X) z) = rise (turn 1) (read z) := by
  refine Prod.ext ?_ rfl
  change heading (value (rotateData a z.1)) (z.2.1.1 + 1) = heading (value z.1) z.2.1.1 + turn 1
  rw [rotate_vector,rotate_ref]

omit [NeZero m] [NeZero l] in
theorem read_mirror (σ : Equiv.Perm X) (z : Panel a (Aux X) m l) (x : ZMod m) (y : ZMod l) :
    read (mirror (along false σ) z x y) = reflect false (read (z (rev x) y)) := by
  refine Prod.ext ?_ rfl
  change heading (value (permute (Sheet.reflect a) (z (rev x) y).1)) _ = _
  rw [permuted_value]
  rfl

omit [NeZero m] [NeZero l] in
theorem read_up (τ : Equiv.Perm X) (z : Panel a (Aux X) m l) (x : ZMod m) (y : ZMod l) :
    read (up (along true τ).symm z x y) = reflect true (read (z x (rev y))) := by
  refine Prod.ext ?_ rfl
  let e : Equiv.Perm (G a) := Equiv.prodComm _ _
  change heading (value (permute e.symm
    (permute (Sheet.reflect a).symm (permute e (z x (rev y)).1)))) (z x (rev y)).2.1.1 = _
  rw [permuted_value,permuted_value,permuted_value]
  rfl

omit [NeZero m] [NeZero l] in
theorem read_turned (σ : Equiv.Perm X) (z : Panel a (Aux X) m l) (x : ZMod l) (y : ZMod m) :
    read (turned (pivoted σ) z x y) = swap (read (z y x)) := by
  refine Prod.ext ?_ rfl
  change heading (value (permute (Equiv.prodComm _ _) (z y x).1)) (z y x).2.1.1 = _
  rw [permuted_value]
  rfl


end Phase

end Sheet
end Half
