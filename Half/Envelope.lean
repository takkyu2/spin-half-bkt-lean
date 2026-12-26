module

public import Half.Origin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! An envelope for all bounded directions at the next height. -/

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


variable {W : ℕ} [NeZero W]
variable {b E H y : ℝ}

theorem cut_once (hG : w ≤ W) (h : l = q*4) (hw : 2*W ≤ q) (hc : A.Short hr W (q*2) b d)
    (hd : 0 ≤ d) (v : ZMod l → ℝ) (hv : Lid W v b) :
    expense hr (A.total (lambda q W • v)) (d*power v + 8*r*w/q) := by
  refine average_price hr (A.sliced W h v) (fun u => ?_) _ (A.sliced_avg hG h hw v)
  apply shift_cost
  apply quarters hr h A.commute _ (fun i => d * power (echo (crop h W v u i)))
  · intro i
    rw [A.twin_total _ (clean_of hG (crop_clean h W v u i))]
    exact hc _ (hv.crop_echo h u i)
  apply add_le_add_left
  simp only [echo_power,← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (crop_power h W v u) hd]

theorem envelope (hG : w ≤ W) (h : l = q*4) (hw : 2*W < q) (hc : A.Short hr W (q*2) b d)
    (hd : 0 ≤ d) (v : ZMod l → ℝ) (hv : Lid W v (lambda q W * b)) :
    expense hr (A.total v) (d / (lambda q W)^2 * power v + 8*r*w/q) := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have he : 0 < lambda q W := sub_pos.mpr ((div_lt_iff₀ hq).mpr
    (by rw [one_mul]; exact_mod_cast hw))
  have hh : Lid W ((lambda q W)⁻¹ • v) b := by
    apply (hv.smul _).mono
    rw [abs_of_pos (inv_pos.mpr he),inv_mul_cancel_left₀ he.ne']
  have hm := A.cut_once hr hG h hw.le hc hd _ hh
  rw [smul_inv_smul₀ he.ne',power_smul,inv_pow,← mul_assoc,← div_eq_mul_inv] at hm
  exact hm

end Sensor

end Sheet
end Half
