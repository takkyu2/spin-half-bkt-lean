module

public import Half.Lid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Propagation of the local energy budget through reflected doubling. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet

open Matrix NormedSpace Polar
open scoped Matrix

variable {n p k a m l : ℕ} {r : ℝ}

open Clock (Ribbon TM Web price bill hRoll vRoll)

open Modes hiding R

variable [NeZero a] [NeZero m] [NeZero l]

set_option synthInstance.maxSize 512

variable {U : Type} [Fintype U] [Nonempty U] {w q j : ℕ} [NeZero w] [NeZero q] [NeZero j]

open Form Cylinder

variable (hr : Ready r a) (g : a*l ≤ side p) {c d t : ℝ}

namespace Sensor

variable (A : Sensor a w U)

variable {W : ℕ} [NeZero W] {b x : ℝ} {v : ZMod l → ℝ}


theorem plus_val (x : ZMod q) (i : ℕ) (h : x.val+i < q) :
    (x + i).val = x.val+i := by
  have hh := ZMod.val_natCast_of_lt h
  rwa [Nat.cast_add,ZMod.natCast_zmod_val] at hh

theorem digit_add (h : l = q*j) (u : ZMod j) (x : ZMod q) (i : ℕ)
    (hx : x.val+i < q) : digits h (u,x+i) = digits h (u,x) + i := by
  rw [digits_def,digits_def,plus_val _ _ hx,← add_assoc,Nat.cast_add (q*u.val+x.val)]

omit [NeZero W] in
theorem back_inside (x : ZMod q) : Inside W q (rev x) ↔ Inside W q x := by
  have := x.val_lt
  unfold Inside
  rw [rev_val]
  omega

omit [NeZero W] in
theorem echo_outside {f : ZMod q → ℝ} (hc : Clean W f) (y : ZMod (q*2))
    (hh : ¬ Inside W q (lowDigit (show q*2=q*2 from rfl) y)) :
    echo f y = 0 := by
  obtain ⟨⟨j,x⟩,rfl⟩ := (digits (show q*2=q*2 from rfl)).surjective y
  rw [read_digits] at hh
  rw [echo_at,halfProfile]
  split
  · exact hc x hh
  exact hc _ (mt (back_inside _).mp hh)

omit [NeZero W] in
theorem bad_start (x : ZMod q) (hb : q < x.val+W) (i : ℕ) (hi : i < W) :
    ¬Inside W q (x+i) := by
  intro hh
  unfold Inside at hh
  have hk := x.val_lt
  by_cases he : x.val+i < q
  · rw [plus_val x i he] at hh; omega
  have ht : x + i = (↑(x.val+i-q) : ZMod q) := by
    rw [Nat.cast_sub (by omega : q ≤ x.val+i),ZMod.natCast_self,sub_zero,
      Nat.cast_add,ZMod.natCast_zmod_val]
  rw [ht] at hh
  rw [ZMod.val_natCast_of_lt (by omega : x.val+i-q < q)] at hh
  omega

theorem clip_echo_start {f : ZMod q → ℝ} (hc : Clean W f)
    (j : ZMod 2) (x : ZMod q) (hb : q < x.val+W) :
    power (clip W (echo f) (digits (show q*2=q*2 from rfl) (j,x))) = 0 := by
  apply sum_eq_zero
  intro i _
  rw [clip,echo_outside hc _ (by rw [map_add,read_digits,map_natCast]; exact bad_start x hb i.val i.val_lt)]
  norm_num

theorem inside_reverse (h : l = q*4) (i : ZMod 4) (x : ZMod q) (hx : x.val + W ≤ q)
    (k : ZMod W) :
    digits h (i, rev (x + k.val)) =
      digits h (i, rev (x + (↑(W-1:ℕ)))) + (rev k).val := by
  have ht := k.val_lt
  rw [← digit_add h _ _ _ (by
    rw [rev_val,plus_val x _ (by omega),rev_val]; omega)]
  congr 2
  have he : (rev k).val + k.val = W-1 := by rw [rev_val]; omega
  rw [← he,Nat.cast_add]
  unfold rev
  abel

end Sensor

end Sheet
end Half
