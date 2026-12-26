module

public import Half.ClipEcho
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Averaging a single cut over the entire height. -/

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


variable {W : ℕ}

def sliced (W : ℕ) (h : l = q*4) (v : ZMod l → ℝ) (u : ZMod l) :=
  stack h (fun i => A.total (crop h W v u i)) ∘ slideY u

omit [Nonempty U] [Fintype U] in
theorem sliced_eq (hc : w ≤ W) (h : l = q*4) (v : ZMod l → ℝ) (u : ZMod l) (z : Panel a U w l) :
    A.sliced W h v u z = ∑ y, maskY h W (y-u) * v y * A.read y z := by
  rw [sliced,Function.comp_apply,stack,← Equiv.sum_comp (Equiv.addRight u),
    ← Equiv.sum_comp (digits h),Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [A.cut_total h i _ (clean_of hc (crop_clean h W v u i))]
  refine sum_congr rfl fun y _ => ?_
  change _ = maskY h W (digits h (i,y)+u-u) * _ * _
  rw [add_sub_cancel_right,A.slide,maskY,read_digits]
  rfl

omit [Nonempty U] [Fintype U] in
theorem sliced_avg (hc : w ≤ W) (h : l = q*4) (hw : 2*W ≤ q) (v : ZMod l → ℝ) (z : Panel a U w l) :
    (∑ u, A.sliced W h v u z) = l * A.total (lambda q W • v) z := by
  simp only [A.sliced_eq hc,total,Pi.smul_apply,smul_eq_mul]
  rw [sum_comm,Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have he : ∑ u, maskY h W (y-u) = l * lambda q W := by
    refine Eq.trans ?_ (mask_sum h W hw)
    exact Equiv.sum_comp (show Equiv.Perm (ZMod l) from
      ⟨(y-·),(y-·),fun _ => sub_sub_cancel ..,fun _ => sub_sub_cancel ..⟩) _
  rw [← Finset.sum_mul,← Finset.sum_mul,he]
  ring

def Short (hr : Ready r a) (W l : ℕ) [NeZero W] [NeZero l] (b d : ℝ) :=
  ∀ v : ZMod l → ℝ, Lid W v b → expense hr (A.total v) (d*power v)

end Sensor

end Sheet
end Half
