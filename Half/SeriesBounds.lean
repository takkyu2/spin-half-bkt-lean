module

public import Half.Controlled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Constants for adding all lower correction layers. -/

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


def limitSize (k : ℕ) := 1 / (tier k:ℝ)^64

theorem limit_angle (n : ℕ) : |(2:ℝ)| * limitSize n ≤ 1 / 10^300 := by
  have ht := pow_le_pow_left₀ (by positivity) (tier_large' n) 64
  rw [limitSize,abs_of_pos two_pos]
  have hn := tier_one n
  generalize (tier n:ℝ) = x at ht hn ⊢
  field_simp
  linarith

theorem limit_layer (h : k ≤ n) : |(-4:ℝ)*tier k| * limitSize n ≤ 1/(tier k:ℝ)^60 := by
  have ht : (tier k:ℝ) ≤ tier n := by unfold tier; gcongr
  rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_nonneg (Nat.cast_nonneg _),limitSize]
  have hp : 0 < (tier k:ℝ) := by positivity
  refine le_trans (mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (pow_pos hp 64) (pow_le_pow_left₀ hp.le ht _)) (by positivity)) ?_
  have hv := tier_large' k
  generalize (tier k:ℝ) = x at hp hv ⊢
  field_simp
  linarith [lower_power hv (by decide : 1 ≤ 3)]

theorem series_fee (hc : cold ρ a) (k : ℕ) :
    1/(scale a k:ℝ)^90 * ((-4:ℝ)*tier k)^2 ≤ 1/10^200 := by
  have ha : (a:ℝ) ≤ scale a k := by
    exact_mod_cast (Nat.le_mul_of_pos_right a (tier_pos k).le)
  have hx := (a_lb hc).trans ha
  have hp := scale_pos a k
  rw [mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (scale_le a k) 2)
      (sq_nonneg _)) (by positivity)) ?_
  generalize (scale a k:ℝ) = x at hx hp ⊢
  field_simp
  linarith [le_self_pow₀ (by linarith : 1 ≤ x) (by decide : 88 ≠ 0)]


end Vortex

end Sheet
end Half
