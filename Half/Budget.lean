module

public import Half.Tiers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Polynomial allowances for the anchor and the exponentially rare support. -/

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


open Real

omit [NeZero a] in
theorem a_cost (hc : cold ρ a) : (a:ℝ) ≤ ρ := by
  linarith [hc.2.2.1,Nat.cast_nonneg (α:=ℝ) a]

omit [NeZero a] in
theorem a_lower (hc : cold ρ a) : 10^150 ≤ (a:ℝ) := by
  have := Box.cold_huge hc
  linarith [hc.2.2.2]

omit [NeZero a] in
theorem seed_large (hc : cold ρ a) : 10^900 ≤ ρ := le_trans (by norm_num) hc.1

omit [NeZero a] in
theorem a_lb (hc : cold ρ a) : 10^850 ≤ (a:ℝ) := by
  linarith [seed_large hc,hc.2.2.2]

omit [NeZero a] in
theorem scale_temp (hc : cold ρ a) (k : ℕ) : ρ ≤ (scale a k : ℝ)^2 := by
  have hn : 1 ≤ (a:ℝ) := by linarith [a_lower hc]
  have ht := tier_large' k
  have hh := hc.2.2.2
  unfold scale
  rw [Nat.cast_mul,mul_pow]
  exact hh.le.trans ((by nlinarith : 2*10^8*(a:ℝ) ≤ (a:ℝ)^2*(10^6:ℝ)^2).trans
    (mul_le_mul_of_nonneg_left (by gcongr) (sq_nonneg _)))

theorem exp_tail (hc : cold ρ a) (k : ℕ) :
    exp (1-rate ρ k) ≤ 1 / (scale a k:ℝ)^2000 := by
  have ha : 0 < (a:ℝ) := Nat.cast_pos.mpr (NeZero.pos a)
  have hp := scale_pos a k
  rw [← exp_log (show 0 < 1 / (scale a k:ℝ)^2000 by positivity),exp_le_exp,
    log_div (by norm_num) (by positivity),log_one,log_pow,scale,Nat.cast_mul,
    log_mul ha.ne' (by positivity),tier,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have he := log_le_sub_one_of_pos (show 0 < (a:ℝ)/10^110 by positivity)
  rw [log_div ha.ne' (by positivity),log_pow] at he
  unfold rate
  push_cast at he ⊢
  linarith [a_cost hc,Box.cold_huge hc,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10),
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
      (show 0 ≤ (k:ℝ)+20 by positivity),Nat.cast_nonneg (α:=ℝ) k]

theorem room_le (k : ℕ) : room k ≤ (tier k:ℝ)^10 := by
  have hr := tier_large' k
  have he : (2:ℝ)^(k+1) ≤ tier k := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k+1 ≤ k+20))
  unfold room
  push_cast
  calc
    _ ≤ 32*(tier k:ℝ)^4 * (5*tier k:ℝ)^2 := by gcongr; linarith
    _ = (tier k:ℝ)^6*800 := by ring
    _ ≤ (tier k:ℝ)^6*(tier k:ℝ)^4 := by
      have ht := pow_le_pow_left₀ (by positivity) hr 4
      gcongr; linarith
    _ = _ := by rw [← pow_add,tier,Nat.cast_pow,Nat.cast_ofNat]

theorem layer_fee (k : ℕ) : 2 * (1 / (tier k:ℝ)^40) * room k ≤ 1 / (mesh k:ℝ)^2 := by
  have hp := tier_one k
  have he : 2 ≤ (tier k:ℝ)^10 := le_trans (by linarith [tier_large' k])
    (le_self_pow₀ hp.le (by decide))
  have ht : 0 < (tier k:ℝ) := by positivity
  refine le_trans (mul_le_mul_of_nonneg_left (room_le k) (by positivity)) ?_
  rw [show (mesh k:ℝ) = (tier k:ℝ)^10 from Nat.cast_pow (tier k) 10]
  generalize (tier k:ℝ) = x at ht he ⊢
  field_simp
  linarith


end Vortex

end Sheet
end Half
