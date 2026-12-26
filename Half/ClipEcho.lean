module

public import Half.Clip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Each length-W interval after folding costs no more than one interval before folding. -/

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


omit [NeZero W] in
theorem guard_drop (z : ZMod q) (t : ℝ) : (guardY W z * t)^2 ≤ t^2 := by
  unfold guardY
  split
  · simp
  simpa using sq_nonneg t

theorem Lid.crop_echo (h : l = q*4) (hv : Lid W v b) (u : ZMod l) (i : ZMod 4) :
    Lid W (echo (crop h W v u i)) b := by
  intro t
  obtain ⟨⟨j,x⟩,rfl⟩ := (digits (show q*2=q*2 from rfl)).surjective t
  rcases lt_or_ge q (x.val+W) with hx|hx
  · rw [clip_echo_start (crop_clean h W v u i) j x hx,Real.sqrt_zero]
    exact (Real.sqrt_nonneg _).trans (hv u)
  have hk (k : ZMod W) : x.val+k.val < q := by have := k.val_lt; omega
  by_cases he : j = 0
  · refine le_trans (Real.sqrt_le_sqrt ?_) (hv (digits h (i,x)+u))
    refine sum_le_sum fun k _ => ?_
    rw [clip,← digit_add _ _ _ _ (hk k),echo_at,halfProfile,ite_eq_left he,crop,clip,
      digit_add h _ _ _ (hk k),add_right_comm (digits h _)]
    exact guard_drop _ _
  let y := rev (x + (↑(W-1:ℕ):ZMod q))
  refine le_trans (Real.sqrt_le_sqrt ?_) (hv (digits h (i,y)+u))
  unfold power
  rw [← Equiv.sum_comp (back W) (fun k => clip W v (digits h (i,y)+u) k ^2)]
  refine sum_le_sum fun k _ => ?_
  rw [clip,← digit_add _ _ _ _ (hk k),echo_at,halfProfile,ite_eq_right he,crop,clip,
    inside_reverse h i x hx k,add_right_comm (digits h _)]
  exact guard_drop _ _

theorem Lid.echo (hv : Lid W v b) (hc : Clean W v) :
    Lid W (Sensor.echo v) b := by
  intro t
  obtain ⟨⟨i,x⟩,rfl⟩ := (digits (show l*2=l*2 from rfl)).surjective t
  rcases lt_or_ge l (x.val+W) with hx|hx
  · rw [clip_echo_start hc i x hx,Real.sqrt_zero]
    exact (Real.sqrt_nonneg _).trans (hv x)
  have hk (k : ZMod W) : x.val+k.val < l := by have := k.val_lt; omega
  by_cases he : i = 0
  · refine le_trans (Real.sqrt_le_sqrt ?_) (hv x)
    refine sum_le_sum fun k _ => ?_
    rw [clip,← digit_add _ _ _ _ (hk k),echo_at,halfProfile,ite_eq_left he,clip]
  let y := rev (x + (↑(W-1:ℕ):ZMod l))
  refine le_trans (Real.sqrt_le_sqrt ?_) (hv y)
  unfold power
  rw [← Equiv.sum_comp (back W) (fun k => clip W v y k ^2)]
  refine sum_le_sum fun k _ => ?_
  rw [clip,← digit_add _ _ _ _ (hk k),echo_at,halfProfile,ite_eq_right he,clip]
  have ht := k.val_lt
  have hu : (rev k).val + k.val = W-1 := by rw [rev_val]; omega
  change v (rev (x+k.val))^2 ≤ v (rev (x + (↑(W-1:ℕ):ZMod l))+(rev k).val)^2
  rw [← hu,Nat.cast_add,← add_assoc,show rev (x + ((rev k).val:ZMod l) + (k.val:ZMod l)) + ((rev k).val:ZMod l) =
    rev (x+(k.val:ZMod l)) by unfold rev; abel]

end Sensor

end Sheet
end Half
