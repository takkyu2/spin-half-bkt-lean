module

public import Half.MirrorFrame
public import Half.RotateScene
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Local readout from a substrip. Padding is checked in lifted integer coordinates. -/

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


variable {p q : ℕ} [NeZero p] [NeZero q]

omit [NeZero m] [NeZero l] [NeZero p] [NeZero q] in
theorem frame_same {Z : Photo a K m l} {T : Photo a K p q}
    (u : ∀ z, Near r z 0 → pix Z (z+x) = pix T (z+y)) :
    (frame Z x).Same (frame T y) r 0 := by
  intro z hz
  exact ⟨congrArg read (u z hz),fun i => congrArg (fun g : Tile a (Label K) => ticket g.2.2 i) (u z hz)⟩

omit [NeZero m] [NeZero l] in
theorem frame_congr (Z : Photo a K m l) (h : project m l x = project m l y) :
    (frame Z x).Same (frame Z y) r 0 :=
  frame_same fun z _ => pix_eq Z (by rw [map_add,map_add,h])

omit [NeZero m] in
theorem int_val {i : ℤ} (hi : 0 ≤ i) (he : i < m) :
    (((i:ZMod m).val):ℤ) = i := by
  rw [← Int.toNat_of_nonneg hi]
  rw [Int.cast_natCast,ZMod.val_natCast_of_lt (show i.toNat < m by omega)]

theorem digits_int (h : m = w*v) (i : ZMod v) {u : ℤ} (h₀ : 0 ≤ u) (h₁ : u < w) :
    Modes.digits h (i,↑u) = (↑(w*i.val:ℕ):ZMod m) + ↑u := by
  rw [Modes.digits_def,Nat.cast_add]
  have ht := congrArg (fun j : ℤ => (j:ZMod m)) (int_val h₀ h₁)
  simp only [Int.cast_natCast] at ht
  rw [ht]

omit [NeZero m] in
theorem slide_frame (Z : Photo a K m l) (i j : ZMod l) :
    (frame (slideY i Z) (centerAt m j)).Same (frame Z (centerAt m (j+i))) r 0 := by
  refine frame_same fun z _ => ?_
  change Z _ ((↑(z+centerAt m j).2:ZMod l)+i) = Z _ _
  simp [centerAt,add_assoc]

omit [NeZero m] in
theorem rows_frame (Z : Photo a K m l) (h : l = q*v)
    (i : ZMod v) (j : ZMod q) (hj : Inside r q j) :
    (frame (rowsAt h i Z) (centerAt m j)).Same
      (frame Z (centerAt m (Modes.digits h (i,j)))) r 0 := by
  refine frame_same fun z hz => ?_
  have he := abs_le.mp hz.2
  simp only [Prod.snd_zero,sub_zero] at he
  change Z _ (Modes.digits h (i,↑(z.2+(j.val:ℤ)))) = Z _ _
  obtain ⟨h₁,h₂⟩ := hj
  rw [digits_int h i (by omega) (by omega)]
  simp only [centerAt,Prod.fst_add,Prod.snd_add,Int.cast_add,
    Int.cast_natCast,ZMod.natCast_zmod_val,Modes.digits_def,Nat.cast_add]
  congr 1
  abel


end Vortex

end Sheet
end Half
