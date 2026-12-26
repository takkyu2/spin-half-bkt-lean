module

public import Half.FrameLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Sampling at the central edge, with arbitrary segment and height indices. -/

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


def hub (h : m = w*v) (i : ZMod v) (y : ZMod l) : Sites m l :=
  (Modes.digits h (i,↑(mid w)),y)

omit [NeZero w] in
theorem mid_room (hu : r < w/2) {x : ℤ} (hx : |x| ≤ r) :
    0 ≤ x+mid w ∧ x+mid w < w := by
  rw [abs_le] at hx
  unfold mid
  omega

omit [NeZero l] in
theorem segment_frame (z : Photo a K m l) (h : m = w*v) (i : ZMod v) (y : ZMod l)
    (hr : r < w/2) :
    (frame (readSegments _ h z i) (centerAt w y)).Same (frame z (lift (hub h i y))) r 0 := by
  refine frame_same fun t ht => ?_
  have he := mid_room hr (x:=t.1) (by simpa only [Prod.fst_zero,sub_zero] using ht.1)
  have hh := mid_room hr (x:=0) (by simp)
  rw [zero_add] at hh
  change z (Modes.digits h (i,↑(t.1+mid w))) (↑(t.2+(y.val:ℤ))) = z _ _
  rw [digits_int h i he.1 he.2]
  simp only [lift,hub,Prod.fst_add,Prod.snd_add,Int.cast_add,Int.cast_natCast,
    ZMod.natCast_zmod_val,digits_int h i hh.1 hh.2]
  congr 1
  abel

omit [NeZero l] in
theorem mid_x (h : m = w*v) (i : ZMod v) (hr : 0 < w/2) :
    (Modes.digits h (i,↑(mid w))).val = w*i.val+(w/2-1) := by
  have he := mid_room (r:=0) hr (x:=0) (by simp)
  rw [zero_add] at he
  rw [Modes.digits_def,ZMod.val_natCast_of_lt]
  · have := int_val he.1 he.2
    unfold mid at *
    omega
  have hu := Nat.mul_le_mul_left w i.val_lt
  rw [Nat.mul_succ] at hu
  have hh := (↑(mid w):ZMod w).val_lt
  omega


end Vortex

end Sheet
end Half
