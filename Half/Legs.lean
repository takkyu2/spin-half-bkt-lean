module

public import Half.BondFlip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Two legs of an oriented path. Reflecting and reversing interchanges their order. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


variable {L M : Lights} {q p : Field} {x y z a : P} {d f : Dir} {h : Move} {b c : Bool} {r s : ℕ}


def signAt (b : Bool) (d : Dir) := if b then d.2 else d.1
def sizeAt (b : Bool) (h : Move) := if b then h.y else h.x
def leg (b : Bool) (h : Move) (d : Dir) := axis b (ray (signAt b d) (sizeAt b h))
def knee (b : Bool) (h : Move) (d : Dir) : P :=
  if (d.1 ^^ d.2) = b then 0 else leg (!b) h d

def traffic (L : Lights) (q : Field) (h : Move) (d : Dir) (b : Bool) : Field :=
  fun x => pin L q h (x-knee b h d) d

theorem sizeAt_le (b : Bool) (hh : h.Fits r) : sizeAt b h ≤ r := by
  cases b <;> exact (by first | exact hh.1 | exact hh.2)

theorem leg_pair (h : Move) (d : Dir) : h.toP d = leg false h d + leg true h d := h.split d

theorem leg_sign (b c : Bool) (d : Dir) :
    signAt c (other b d) = if b = c then signAt c d else !signAt c d := by
  cases b <;> cases c <;> rfl

theorem knee_eq (b c : Bool) (h : Move) (d : Dir) :
    mir b (-knee c h d + h.toP d) = mir b (leg c h d) - knee c h (other b d) := by
  change _ = _ - knee c h (bounce (!b) d)
  rcases d with ⟨_|_,_|_⟩ <;> cases b <;> cases c <;>
    simp [mir,knee,bounce,Move.toP,leg,axis,ray,signAt,sizeAt,sub_eq_add_neg]

theorem Reflected.traffic_eq (u : Reflected b a L M q p) (h : Move) (d : Dir) (c : Bool) (x : P) :
    traffic L q h d c x =
      traffic M p h (other b d) c (onFace b a (x+leg c h d)) := by
  rw [traffic,traffic,u.pin_eq,sub_eq_add_neg,add_assoc,mirrored,knee_eq,mirrored,add_sub_assoc]

theorem traffic_diff (L : Lights) (q : Field) (h : Move) (d : Dir) (x : P) :
    (traffic L q h d false x - traffic L q h d false (x-leg false h d)) +
    (traffic L q h d true x - traffic L q h d true (x-leg true h d)) =
    pin L q h x d - pin L q h (x-h.toP d) d := by
  rw [leg_pair]
  cases he : d.1 ^^ d.2 <;> simp [traffic,knee,he,sub_sub,add_comm]


end Vortex

end Sheet
end Half
