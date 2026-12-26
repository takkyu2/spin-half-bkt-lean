module

public import Half.Reserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! A single small parameter for quadratic interpolation and propagation of each integer layer. -/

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


set_option exponentiation.threshold 5000

variable {ρ C D B : ℝ} {hr : Ready ρ a}


def ceiling (k : ℕ) := (tier k:ℝ)^80

theorem ceiling_pos (k : ℕ) : 0 < ceiling k := by have := tier_one k; unfold ceiling; positivity

theorem cap_pos (k : ℕ) : 0 < cap k := by have := tier_one k; unfold cap; positivity

theorem ceiling_cap (k : ℕ) : 1 ≤ ceiling k*(cap k)^2 := by
  rw [ceiling,cap,div_pow,← pow_mul,one_pow,show 40*2=80 by decide]
  have := tier_one k
  field_simp
  exact le_rfl

theorem bill_le (a k : ℕ) [NeZero a] : bill a k ≤ ceiling k := by
  have ht := tier_one k
  have hu := scale_one a k
  exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) (one_le_pow₀ hu.le)).trans
    ((by norm_num : (1:ℝ)/1 ≤ 1).trans (one_le_pow₀ ht.le))

theorem allowance_pos (a k : ℕ) [NeZero a] : 0 < allowance a k := by
  have := scale_pos a k
  unfold allowance
  positivity

theorem allowance_small (a k : ℕ) [NeZero a] : allowance a k ≤ 1/10^6 :=
  one_div_le_one_div_of_le (by positivity)
    (lower_power ((tier_large' _).trans (scale_le _ _)) (by decide))

theorem allocation (a k : ℕ) [NeZero a] : 10^8*allowance a k*ceiling k ≤ bill a k := by
  rw [allowance,ceiling,bill]
  have hx := (tier_large' k).trans (scale_le a k)
  have hv := scale_pos a k
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (scale_le a k) 80)
    (by positivity)) ?_
  generalize (scale a k:ℝ) = x at hx hv ⊢
  field_simp
  linarith [pow_le_pow_left₀ (by positivity) hx 60]

theorem setup (hc : cold ρ a) (k : ℕ) :
    8*(ρ*span k+span k)/anchor a k ≤ allowance a k ^ 3 := by
  have hx := (tier_large' k).trans (scale_le a k)
  have hp := scale_one a k
  have he := (span_real k).trans (pow_le_pow_left₀ (by positivity) (scale_le a k) 5)
  rw [show (anchor a k:ℝ) = (scale a k:ℝ)^900 from Nat.cast_pow _ _,allowance,
    div_pow,one_pow,← pow_mul,show 240*3=720 by decide]
  have h₁ : (span k:ℝ) ≤ (scale a k:ℝ)^7 := he.trans (pow_le_pow_right₀ hp.le (by decide))
  refine le_trans (b:=8*((scale a k:ℝ)^2*(scale a k:ℝ)^5+(scale a k:ℝ)^7)/
    (scale a k:ℝ)^900) (by have := scale_temp hc k; gcongr) ?_
  generalize (scale a k:ℝ) = x at hx hp ⊢
  rw [← pow_add,show 2+5=7 by decide,← two_mul]
  have hv : 0 < x := by linarith
  field_simp
  linarith [lower_power hx (by decide : 1 ≤ 173)]


end Vortex

end Sheet
end Half
