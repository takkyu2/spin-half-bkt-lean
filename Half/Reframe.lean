module

public import Half.MirrorFrame
public import Half.RotateScene
public import Half.PhotoCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Horizontal and vertical observations with the same transfer operator. -/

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


def exchangePhoto (z : Photo a K m l) : Photo a K l m := turned (rightAngle K) z

variable (z : Photo a K m l)

omit [NeZero m] [NeZero l] in
theorem turned_frame (x : P) :
    (frame z x).acrossGrid = frame (exchangePhoto z) x.swap := by
  have he :
      (frame z x).acrossGrid.node = (frame (exchangePhoto z) x.swap).node := by
    funext y
    change Phase.swap (read (pix z (y.swap+x))) =
      read (turned (pivoted (Equiv.refl _)) z _ _)
    rw [read_turned]
    rfl
  exact congrArg₂ Scene.mk he rfl

omit [NeZero m] [NeZero l] in
theorem double_exchange : exchangePhoto (exchangePhoto z) = z := by
  funext x y
  refine Prod.ext ?_ ?_
  · refine Prod.ext ?_ ?_
    · exact Subtype.ext rfl
    rfl
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext b
  change (z x y).2.1.2 (!(!b)) = _
  rw [Bool.not_not]

def horizontal (k : ℕ) (b : Bool) (z : Photo a K m l) (i : Sites m l) :=
  if b then response k true (exchangePhoto z) i.swap else response k false z i

theorem sample_frame (k : ℕ) (b : Bool) (x : P) :
    Scene.sample k b (frame z x) = horizontal k b z (project m l x) := by
  cases b
  · rw [Scene.sample,horizontal,ite_eq_right (by decide : ¬false = true),
      ite_eq_right (by decide : ¬false = true),response_eq z k false x rfl,frame,
      (shifted _ _).layer_eq,zero_add]
  rw [Scene.sample,horizontal,ite_eq_left rfl,ite_eq_left rfl,turned_frame,
    response_eq (i:=(project m l x).swap) (exchangePhoto z) k true x.swap rfl,frame,(shifted _ _).layer_eq,zero_add]

theorem frame_residue (n : ℕ) (x : P) :
    (frame z x).residue n 0 = survivor n z (project m l x) := by
  rw [survivor_eq z n x rfl,frame,(shifted _ _).residue_eq,zero_add]

theorem angle_swap (i : Sites m l) :
    angleAt false (exchangePhoto z) i.swap = angleAt true z i := by
  rw [angle_step,angle_step]
  simp only [Modes.dir,Bool.false_eq_true,ite_false,ite_true,atTile,Prod.fst_add,
    Prod.snd_add,Prod.fst_swap,Prod.snd_swap,add_zero,see,exchangePhoto,rightAngle,read_turned,
    jump_swap]
  rfl


end Vortex

end Sheet
end Half
