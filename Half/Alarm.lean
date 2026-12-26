module

public import Half.VortexBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! A one-face residual charge test including the displacement of the face under row reflection. -/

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


set_option exponentiation.threshold 5000

variable {ρ C D B : ℝ} {hr : Ready ρ a}


variable {ι : Type} [Fintype ι] {f : ι → Sites m l} {i u : Sites m l}


open Scene (reach)

abbrev widthAt (n : ℕ) := 2*gapSize n

theorem width_dyad (n : ℕ) : Dyad (widthAt n) := Dyad.two.mul (gap_dyad n)

theorem width_reach (n : ℕ) : reach n < widthAt n / 2 := by
  rw [widthAt,Nat.mul_div_cancel_left _ (by decide)]
  have he : reach n ≤ reach (n+1) := Scene.reach_mono (Nat.le_succ _)
  have hs := (span_le n).trans (Nat.pow_le_pow_right (tier_pos n).le (show 5 ≤ 8 by decide))
  have ht := he.trans_lt (wide n)
  unfold span at hs
  exact lt_of_lt_of_le ht (by unfold gapSize; omega)

def alarm (n : ℕ) (y : ZMod l) (z : Photo a K w l) :=
  (frame z (centerAt w y)).residue n 0 ≠ 0

omit [NeZero w] [NeZero l] in
theorem alarm_flip (h : w = widthAt n) (z : Photo a K w l) (y : ZMod l) :
    alarm n y (mirror (left K) z) ↔ alarm n y z := by
  rw [alarm,alarm,(mid_symmetry z (w:=gapSize n) h y).residue_eq,
    show onFace false (e false) 0 = 0 by simp [onFace,around,mir,e,axis],neg_ne_zero]

theorem alarm_up (z : Photo a K w l) (y : ZMod l) :
    alarm n y (up (top K) z) ↔ alarm n (rev y-1) z := by
  have he : onFace true 0 0 = -e true := by simp [onFace,around,mir]
  rw [alarm,alarm,(height_symmetry z y).residue_eq,he,neg_ne_zero]
  unfold frame
  rw [(shifted _ _).residue_eq,(shifted _ _).residue_eq,zero_add]
  have hh : project w l (-e true + centerAt w (rev y)) = project w l (centerAt w (rev y-1)) := by
    simp [project,centerAt,e,axis,sub_eq_add_neg,add_comm]
  exact iff_of_eq (congrArg (· ≠ 0) (by
    rw [← survivor_eq z n _ hh,survivor_eq z n _ rfl]))

theorem mirror_row {y : ZMod l} (h : Inside (r+1) l y) :
    Inside r l (rev y-1) := by
  have ht := rev_val y
  have hv : rev y-1 = (↑((rev y).val-1:ℕ):ZMod l) := by
    rw [Nat.cast_sub (by unfold Inside at h; omega),ZMod.natCast_zmod_val,Nat.cast_one]
  unfold Inside at *
  rw [hv,ZMod.val_natCast_of_lt (by omega)]
  omega


end Vortex

end Sheet
end Half
