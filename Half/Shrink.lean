module

public import Half.LongStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Quadratic prices by normalizing the total energy of a profile. -/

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


theorem shrink (v : ZMod l → ℝ) (hd : 0 < d)
    (hc : ∀ u : ZMod l → ℝ, d*power u ≤ 1 → expense hr (A.total u) 2)
    (hv : d*power v ≤ 1/10^12) :
    expense hr (A.total v) ((10^10*d)*power v) := by
  rcases (power_nn v).eq_or_lt with hz|hz
  · have he : A.total v = fun _ => 0 := by
      funext z; simp [total,power_zero _ hz.symm]
    rw [he,← hz,mul_zero]
    exact Kit.costs.zero _
  let x := Real.sqrt (d*power v)
  have hx : 0 < x := by unfold x; positivity
  have he : x^2 = d*power v := Real.sq_sqrt (by positivity)
  have hs : x ≤ 1/10^6 := by nlinarith
  have hh := hc (x⁻¹ • v) (by
    rw [power_smul,inv_pow,he]
    apply le_of_eq
    field_simp)
  have ht := (A.odd hr _ _).short hh le_rfl hx hs
  rw [A.scale,smul_inv_smul₀ hx.ne',he,← mul_assoc] at ht
  exact ht


end Sensor

end Sheet
end Half
