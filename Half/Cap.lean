module

public import Half.Origin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Normalization of a test vector preserving a uniform coefficient cap. -/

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
variable {b H x y : ℝ} {v : ZMod l → ℝ}

theorem along (hw : W ≤ l) (hb : 0 ≤ b) (hH : 0 < H) (hs : 1 ≤ H*b^2)
    (hx : x^2 = H*power v) (hp : 0 < x) (hv : Lid W v b) (ht : 0 < t) (ht' : t ≤ max 1 x) :
    Lid W ((t/x) • v) b := by
  rcases le_max_iff.mp ht' with hh|hh
  · apply Lid.of_power hw hb
    rw [power_smul,div_pow,hx]
    have hv' : 0 < power v := pos_of_mul_pos_right (hx ▸ sq_pos_of_pos hp) hH.le
    rw [show t^2/(H*power v) * power v = t^2/H by field_simp,div_le_iff₀' hH]
    exact (pow_le_one₀ ht.le hh).trans hs
  apply (hv.smul (t/x)).mono
  rw [abs_of_pos (by positivity : 0 < t/x)]
  exact mul_le_of_le_one_left hb ((div_le_one hp).mpr hh)

theorem smooth (hw : W ≤ l) (hd : 0 ≤ d) (hb : 0 ≤ b) (hH : 0 < H) (hs : 1 ≤ H*b^2)
    (h₁ : d ≤ H) (hy : 0 ≤ y) (hy' : y ≤ 1/10^6)
    (hv : Lid W v b)
    (hc : ∀ u : ℝ, Lid W (u • v) b →
      (kit hr g w U).costs (A.total (u • v)) (y^3+d*power (u • v))) :
    (kit hr g w U).costs (A.total v) ((d+10^5*y*H)*power v) := by
  rcases (power_nn v).eq_or_lt with he|he
  · have hz : A.total v = fun _ => 0 := by funext z; simp [total,power_zero v he.symm]
    rw [hz,← he,mul_zero]
    exact Kit.costs.zero _
  let x := Real.sqrt (H*power v)
  have hp : 0 < x := Real.sqrt_pos.mpr (by positivity)
  have hx : x^2 = H*power v := Real.sq_sqrt (by positivity)
  have ht : (d+10^5*y*H)*power v = (d/H+10^5*y)*x^2 := by
    rw [hx]; field_simp
  rw [ht]
  apply (A.odd hr g v).transfer (by positivity) ((div_le_one hH).mpr h₁) hy hy' hp
  intro t ht ht'
  have hu := hc _ (along hw hb hH hs hx hp hv ht ht')
  rwa [A.scale,power_smul,div_pow,hx,show d*(t^2/(H*power v)*power v) = d/H*t^2 by
    field_simp] at hu

end Sensor

end Sheet
end Half
