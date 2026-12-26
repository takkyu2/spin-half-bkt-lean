module

public import Half.PhotoCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Lift a quarter-turn seam to a uniform translation rule for links. -/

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


def ink (d : Bool) (i : ℤ) := if d then turn (i:ℝ) else 0

def spiral (d : Bool) (z : Photo a K m l) : Scene where
  node x := rise (ink d (x.1/m)) ((photo z).node x)
  light := (photo z).light

variable (d : Bool) (z : Photo a K m l)

omit [NeZero m] [NeZero l] in
theorem spiral_flat : spiral false z = photo z := by
  have he : (spiral false z).node = (photo z).node := by
    funext x; simp [spiral,rise,ink]
  exact congrArg₂ Scene.mk he rfl

omit [NeZero m] [NeZero l] in
theorem spiral_shift (h : project m l x = 0) (y : P) :
    (spiral d z).node (y+x) = rise (ink d (x.1/m)) ((spiral d z).node y) := by
  have hd : (m:ℤ) ∣ x.1 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (congrArg Prod.fst h)
  have he := pix_eq z (x:=y+x) (y:=y) (by rw [map_add,h,add_zero])
  cases d <;> simp [spiral,photo,he,rise,Int.add_ediv_of_dvd_right hd,ink,add_assoc]

omit [NeZero m] [NeZero l] in
theorem spiral_period (h : project m l x = 0) : (spiral d z).Shift x (spiral d z) := by
  refine ⟨fun b y => ?_,(photo_period z h).light⟩
  rw [Scene.link,Scene.link,add_right_comm y x,spiral_shift _ _ h,spiral_shift _ _ h,jump_rise]

omit [NeZero l] in
theorem one_turn (x : P) :
    (spiral true z).node (x+((m:ℤ),0)) = rise (turn 1) ((spiral true z).node x) := by
  have hm : (m:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have he : project m l ((m:ℤ),0) = 0 := by simp [project]
  rw [spiral_shift _ _ he]
  simp [ink,Int.ediv_self hm]

theorem spiral_congr (x : P) {i : Sites m l} (h : project m l x = i) :
    (spiral d z).Shift (x-lift i) (spiral d z) :=
  spiral_period d z (by rw [map_sub,h,projected,sub_self])

theorem spiral_layer (n : ℕ) (b : Bool) (x : P) {i : Sites m l} (h : project m l x = i) :
    (spiral d z).layer n b (lift i) = (spiral d z).layer n b x := by
  rw [(spiral_congr _ _ x h).layer_eq,add_sub_cancel]

theorem spiral_link (b : Bool) (x : P) {i : Sites m l} (h : project m l x = i) :
    (spiral d z).link b (lift i) = (spiral d z).link b x := by
  rw [(spiral_congr _ _ x h).links,add_sub_cancel]

theorem spiral_residue (n : ℕ) (x : P) {i : Sites m l} (h : project m l x = i) :
    (spiral d z).residue n (lift i) = (spiral d z).residue n x := by
  rw [(spiral_congr _ _ x h).residue_eq,add_sub_cancel]


end Vortex

end Sheet
end Half
