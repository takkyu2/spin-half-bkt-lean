module

public import Half.RevProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Exact loss at the four cuts, averaged over their origin. -/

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


def guardY (w : ℕ) (y : ZMod q) : ℝ := if Inside w q y then 1 else 0

def lambda (q w : ℕ) : ℝ := 1-2*(w:ℝ)/q

theorem guard_sum (w : ℕ) (h : 2*w ≤ q) :
    (∑ y : ZMod q, guardY w y) = q * lambda q w := by
  have he : ∑ y : ZMod q, guardY w y = ∑ _ ∈ Ico w (q-w), (1:ℝ) := by
    unfold guardY
    rw [← Finset.sum_filter]
    apply sum_bij (fun y _ => y.val)
    · intro y hy
      have hh := (Finset.mem_filter.mp hy).2
      change w ≤ y.val ∧ y.val+w < q at hh
      rw [mem_Ico]; omega
    · exact fun _ _ _ _ he => ZMod.val_injective q he
    · intro k hk
      rw [mem_Ico] at hk
      have ht : k < q := by omega
      refine ⟨(k : ZMod q),Finset.mem_filter.mpr ⟨mem_univ _,?_⟩,ZMod.val_natCast_of_lt ht⟩
      unfold Inside
      rw [ZMod.val_natCast_of_lt ht]
      omega
    exact fun _ _ => rfl
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  rw [he,sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one,Nat.cast_sub (by omega),
    Nat.cast_sub (by omega),lambda]
  field_simp
  ring

def maskY (h : l = q*4) (w : ℕ) (y : ZMod l) := guardY w (lowDigit h y)

theorem mask_sum (h : l = q*4) (w : ℕ) (hw : 2*w ≤ q) :
    (∑ y, maskY h w y) = l * lambda q w := by
  rw [← Equiv.sum_comp (digits h),Fintype.sum_prod_type]
  simp only [maskY,read_digits,guard_sum w hw,sum_const,card_univ,ZMod.card,nsmul_eq_mul,h]
  push_cast
  ring

def crop (h : l = q*4) (w : ℕ) (v : ZMod l → ℝ) (u : ZMod l) (i : ZMod 4) (y : ZMod q) :=
  guardY w y * v (digits h (i,y) + u)

theorem crop_clean (h : l = q*4) (w : ℕ) (v : ZMod l → ℝ) (u : ZMod l) (i : ZMod 4) :
    Clean w (crop h w v u i) := by
  intro y hy
  simp [crop,guardY,hy]

theorem crop_cap (h : l = q*4) (w : ℕ) {v : ZMod l → ℝ} (u : ZMod l) (i : ZMod 4)
    (hc : Capped v c) : Capped (crop h w v u i) c := by
  intro y
  rw [crop,abs_mul]
  refine le_trans ?_ (hc (digits h (i,y) + u))
  exact mul_le_of_le_one_left (abs_nonneg _) (by unfold guardY; split <;> simp)

theorem crop_power (h : l = q*4) (w : ℕ) (v : ZMod l → ℝ) (u : ZMod l) :
    (∑ i, power (crop h w v u i)) ≤ power v := by
  unfold power
  rw [← Equiv.sum_comp (Equiv.addRight u),← Equiv.sum_comp (digits h),
    Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => sum_le_sum fun y _ => ?_
  rw [crop,guardY]
  split
  · rw [one_mul]; exact le_rfl
  rw [zero_mul,zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

end Sensor

end Sheet
end Half
