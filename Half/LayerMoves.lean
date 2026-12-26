module

public import Half.FlipScene
public import Half.Residue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Symmetry identities for the corrected forms at all scales. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


open Phase

variable {x y z a : P} {b c : Bool} {n j k r s : ℕ}

namespace Scene

variable {S T : Scene}


theorem Mirror.layer_eq (u : Mirror b a S T) (k : ℕ) (c : Bool) (x : P) :
    S.layer k c x = modSign b c * T.layer k c (onEdge b c a x) :=
  (u.charge.roll (program k)).deposit_eq _ _ _

theorem Mirror.residue_eq (u : Mirror b a S T) (n : ℕ) (x : P) :
    S.residue n x = - T.residue n (onFace b a x) :=
  (u.charge.roll (program n)).charge _

theorem Shift.residue_eq (u : Shift a S T) (n : ℕ) (x : P) :
    S.residue n x = T.residue n (x+a) := (u.charge.roll (program n)).charge _

theorem Shift.layer_eq (u : Shift a S T) (k : ℕ) (c : Bool) (x : P) :
    S.layer k c x = T.layer k c (x+a) := (u.charge.roll (program k)).deposit_eq _ _ _

theorem Shift.sheet_eq (u : Shift a S T) (k : ℕ) (c : Bool) (x : P) :
    S.sheet k c x = T.sheet k c (x+a) := u.charge.deposit_eq _ _ _

theorem Shift.corrected_eq (u : Shift a S T) (k : ℕ) (c : Bool) (x : P) :
    S.corrected k c x = T.corrected k c (x+a) := by
  rw [corrected,corrected,u.links,u.sheet_eq]

theorem corrected_turn (S : Scene) (n : ℕ) (b : Bool) (x : P) :
    turn (S.corrected n b x) = (S.node (x+e b)).1 - (S.node x).1 := by
  rw [corrected,map_sub,turn_four,sub_zero,S.link_turn]

theorem corrected_sum (S : Scene) (n : ℕ) (b : Bool) (x : P) :
    S.corrected n b x = S.link b x - 4*∑ k ∈ range n, (S.layer k b x : ℝ) := by
  rw [corrected,sheet_sum,Int.cast_sum]


end Scene

end Vortex

end Sheet
end Half
