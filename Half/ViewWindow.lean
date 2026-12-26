module

public import Half.Spiral
public import Half.LaneFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! The transfer test reads the actual twisted configuration, including a possible crossing of the seam. -/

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


abbrev dial (K : ℕ) := clock (Coins K)

def base (w : ℕ) (x : ZMod m) : ℤ := (↑(w/2:ℕ):ℤ)+x.val

def origin (w : ℕ) (i : Sites m l) : P := (mid w+base w i.1,i.2.val)

variable (z : Photo a K m l) (d : Bool)

omit [NeZero l] [NeZero w] in
theorem glimpse (hw : w*2 ≤ m) (i : ZMod m) (x : P) (hx : 0 ≤ x.1) (he : x.1 < w) :
    let y := (x.1+base w i,x.2)
    (photo (view w d (dial K) i z)).node x = (spiral d z).node y ∧
      ∀ t, (photo (view w d (dial K) i z)).light t x = (spiral d z).light t y := by
  intro y
  let k := w/2+(x.1:ZMod w).val
  have hv := int_val hx he
  have ht : k < m := by unfold k; omega
  have hs : (k:ℤ) + i.val = y.1 := by unfold y base k; push_cast; omega
  have hy : pix z y = z ((k:ZMod m)+i) x.2 := by
    change z (↑y.1) x.2 = _
    rw [← hs,Int.cast_add,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val]
  have hh : pix (view w d (dial K) i z) x =
      if k+i.val < m then pix z y else adjust a d (dial K) (pix z y) := by
    change travel d (dial K) i z (k:ZMod m) _ = _
    rw [travel_at,ZMod.val_natCast_of_lt ht,hy]
  simp only [photo,spiral,hh]
  by_cases h : k+i.val < m
  · have h₀ : y.1/(m:ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    simp [h,h₀,rise,ink]
  have hm : 0 < (m:ℤ) := by exact_mod_cast NeZero.pos m
  have h₁ : y.1/(m:ℤ) = 1 :=
    (Int.ediv_eq_iff_of_pos hm).mpr (by have := i.val_lt; omega)
  cases d
  · simp [h,rise,ink,adjust]
  rw [ite_eq_right h,h₁,show adjust a true (dial K) = spinTile a (dial K) by rfl,
    read_spin,ink,ite_eq_left rfl,Int.cast_one]
  exact ⟨rfl,fun _ => rfl⟩

omit [NeZero l] [NeZero w] in
theorem view_frame (hw : w*2 ≤ m) (i : Sites m l) (hr : r < w/2) :
    (frame (view w d (dial K) i.1 z) (centerAt w i.2)).Same
      (atPoint (spiral d z) (origin w i)) r 0 := by
  intro y hy
  have hz := mid_room hr (x:=y.1) (by simpa only [Prod.fst_zero,sub_zero] using hy.1)
  have he := glimpse z d hw i.1 (y+centerAt w i.2) hz.1 hz.2
  have ht : ((y+centerAt w i.2).1+base w i.1,(y+centerAt w i.2).2) = y+origin w i := by
    simp [centerAt,origin,Prod.ext_iff,add_assoc]
  dsimp only at he
  rw [ht] at he
  exact he


end Vortex

end Sheet
end Half
