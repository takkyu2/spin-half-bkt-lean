module

public import Half.Coupon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! An energy constraint on every short cyclic interval, stable under distant cuts. -/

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


def clip (W : ℕ) (v : ZMod l → ℝ) (u : ZMod l) (i : ZMod W) := v (u+i.val)

def Lid (W : ℕ) [NeZero W] (v : ZMod l → ℝ) (b : ℝ) :=
  ∀ u, Real.sqrt (power (clip W v u)) ≤ b

omit [NeZero l] in
theorem Lid.mono (h : Lid W v b) (he : b ≤ x) : Lid W v x := fun u => (h u).trans he

omit [NeZero l] [NeZero W] in
theorem clip_smul (x : ℝ) (v : ZMod l → ℝ) (u : ZMod l) :
    clip W (x • v) u = x • clip W v u := rfl

omit [NeZero l] in
theorem Lid.smul (h : Lid W v b) (x : ℝ) : Lid W (x • v) (|x| * b) := by
  intro u
  rw [clip_smul,power_smul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  exact mul_le_mul_of_nonneg_left (h u) (abs_nonneg _)

omit [NeZero l] in
theorem Lid.of_cap (h : Capped v c) (hb : 0 ≤ b) (he : W*c^2 ≤ b^2) : Lid W v b := by
  intro u
  apply (Real.sqrt_le_iff).mpr
  refine ⟨hb,le_trans ?_ he⟩
  refine le_trans (sum_le_sum (g:=fun _ => c^2) fun _ _ => ?_) ?_
  · exact (sq_le_sq.mpr ((h _).trans (le_abs_self c)))
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,le_rfl]

theorem clip_power (hw : W ≤ l) (v : ZMod l → ℝ) (u : ZMod l) :
    power (clip W v u) ≤ power v := by
  let e (i : ZMod W) := u + i.val
  have hi : Function.Injective e := by
    intro x y h
    have hx := x.val_lt
    have hy := y.val_lt
    have he := congrArg ZMod.val (add_left_cancel (show u+x.val = u+y.val from h))
    rw [ZMod.val_natCast_of_lt (by omega : x.val < l),
      ZMod.val_natCast_of_lt (by omega : y.val < l)] at he
    exact ZMod.val_injective _ he
  change (∑ i, v (e i)^2) ≤ _
  exact le_trans (sum_image (f := fun i => v i ^2) (s := univ) hi.injOn).symm.le
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))

theorem Lid.of_power (hw : W ≤ l) (hb : 0 ≤ b) (he : power v ≤ b^2) : Lid W v b :=
  fun u => Real.sqrt_le_iff.mpr ⟨hb,(clip_power hw v u).trans he⟩

theorem Lid.bound (h : Lid W v b) : W * power v ≤ l*b^2 := by
  have hh (u : ZMod l) : power (clip W v u) ≤ b^2 := (Real.sqrt_le_iff.mp (h u)).2
  have he (i : ZMod W) : ∑ u, clip W v u i ^ 2 = power v :=
    Equiv.sum_comp (Equiv.addRight (i.val:ZMod l)) (fun y => v y^2)
  have hk := sum_le_sum (s:=univ) fun u _ => hh u
  unfold power at hk
  rw [sum_comm] at hk
  simpa only [he,sum_const,card_univ,ZMod.card,nsmul_eq_mul] using! hk

omit [NeZero w] [NeZero W] in
theorem clean_of (hw : w ≤ W) (h : Clean W v) : Clean w v := by
  intro y hy
  apply h
  unfold Inside at *
  omega

end Sensor

end Sheet
end Half
