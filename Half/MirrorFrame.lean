module

public import Half.Photo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Reflections of lifted panels in the centre of a measured edge. -/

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


def frame (z : Photo a K m l) (x : P) := atPoint (photo z) x

def left (K : ℕ) := along false (Equiv.refl (Coins K))
def top (K : ℕ) := (along true (Equiv.refl (Coins K))).symm
def rightAngle (K : ℕ) := pivoted (Equiv.refl (Coins K))

def mid (m : ℕ) : ℤ := (↑(m/2:ℕ):ℤ)-1
def centerAt (m : ℕ) (y : ZMod l) : P := (mid m,y.val)

variable (z : Photo a K m l)

omit [NeZero m] [NeZero w] in
theorem mid_eq (h : m = 2*w) : mid m = (w:ℤ)-1 := by
  unfold mid; rw [h,Nat.mul_div_cancel_left _ (by decide)]

omit [NeZero l] [NeZero m] [NeZero w] in
theorem mid_symmetry (h : m = 2*w) (y : ZMod l) :
    (frame (mirror (left K) z) (centerAt m y)).Mirror false (e false)
      (frame z (centerAt m y)) := by
  have he (x : ℤ) : rev (↑(x+mid m):ZMod m) = (↑(1-x+mid m):ZMod m) := by
    rw [rev,← Int.cast_one (R:=ZMod m),← Int.cast_neg,← Int.cast_sub,
      ZMod.intCast_eq_intCast_iff_dvd_sub,mid_eq h]
    convert dvd_refl (m:ℤ) using 1
    omega
  have hp (x : P) :
      pix (mirror (left K) z) (x+centerAt m y) =
      reflectTile a (left K) (pix z (around false (e false) x + centerAt m y)) := by
    simp only [pix,mirror_apply,centerAt,Prod.fst_add,Prod.snd_add,around,e,axis,mir,
      Bool.false_eq_true,ite_false,zero_add,he,sub_eq_add_neg]
  refine ⟨fun x => ?_,fun i x => ?_⟩
  · change read (pix (mirror _ z) _) = _
    rw [hp]
    refine Prod.ext ?_ rfl
    change heading (value (permute (Sheet.reflect a) _)) _ = _
    rw [permuted_value]
    rfl
  change ticket (pix (mirror _ z) _).2.2 i = _
  rw [hp]
  rfl

omit [NeZero m] in
theorem height_symmetry (y : ZMod l) :
    (frame (up (top K) z) (centerAt m y)).Mirror true 0 (frame z (centerAt m (rev y))) := by
  have he (x : ℤ) :
      rev (↑(x+(y.val:ℤ)):ZMod l) = (↑(-x+((rev y).val:ℤ)):ZMod l) := by
    simp [rev]; abel
  have hh (x : P) : (↑(x+centerAt m y).1:ZMod m) =
      (↑(around true 0 x + centerAt m (rev y)).1:ZMod m) := by simp [centerAt,around,mir]
  have hv (x : P) : rev (↑(x+centerAt m y).2:ZMod l) =
      (↑(around true 0 x + centerAt m (rev y)).2:ZMod l) := by simpa [centerAt,around,mir] using he x.2
  refine ⟨fun x => ?_,fun i x => ?_⟩
  · change read (up (along true (Equiv.refl _)).symm z _ _) = Phase.reflect _ (read (pix z _))
    rw [read_up,hv,hh]
    rfl
  change ticket (z (↑(x+centerAt m y).1) (rev ↑(x+centerAt m y).2)).2.2 i = _
  rw [hv,hh]
  rfl


end Vortex

end Sheet
end Half
