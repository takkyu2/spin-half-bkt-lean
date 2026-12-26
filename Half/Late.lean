module

public import Half.Early
public import Half.SeriesBounds
public import Half.RareUnion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Uniform arithmetic for a late induction step. The temperature is fixed as the level increases. -/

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


abbrev lag (n : ℕ) := n / 8192
def Big (n : ℕ) := 10^12 ≤ n
def demand (n : ℕ) : ℝ := 10^32 * n

omit [NeZero a] in
theorem late_big (hc : cold ρ a) (he : ¬early ρ n) : Big n := by
  unfold early at he
  unfold Big
  exact_mod_cast (show (10:ℝ)^12 ≤ n by linarith [Box.cold_huge hc])

theorem lag_lt (h : Big n) : lag n < n := by unfold lag; unfold Big at h; omega

theorem lag_mul (n : ℕ) : n ≤ 2^(lag n+13) := by
  rw [pow_add]
  have := Nat.lt_two_pow_self (n:=lag n)
  unfold lag at *; omega

theorem room_half (h : Big n) : 10^40*n ≤ 2^(n/2) := by
  refine le_trans (Nat.mul_le_mul (by norm_num : 10^40 ≤ 2^140) (lag_mul n)) ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold lag; unfold Big at h; omega)

theorem gap_room (n : ℕ) : 1000*2^n ≤ gapSize n := by
  refine le_trans (Nat.mul_le_mul_right _ (by norm_num : 1000 ≤ 2^10)) ?_
  rw [gapSize,tier,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem lag_small (h : Big n) : gapSize (lag n) ≤ 2^(n/2) := by
  rw [gapSize,tier,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold lag; unfold Big at h; omega)

omit [NeZero a] in
theorem late_anchor (hc : cold ρ a) (he : ¬early ρ n) :
    anchor a (lag n) * 2 ≤ gapSize n := by
  have hn := late_big hc he
  have ha : a ≤ 10^130*n := by
    unfold early at he
    exact_mod_cast (show (a:ℝ) ≤ 10^130*n by linarith [a_cost hc])
  have ht : a ≤ 2^(450+(lag n+13)) := by
    rw [pow_add]
    exact ha.trans (Nat.mul_le_mul (by norm_num) (lag_mul n))
  rw [anchor,scale,tier,gapSize,tier,← pow_mul]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ht) _))
  rw [← pow_add,← pow_mul,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by unfold lag; unfold Big at hn; omega)

theorem lag_limit (h : Big n) :
    (2:ℝ)*10^40 / 2^(n/2) ≤ limitSize (lag n) := by
  have ht : (2:ℝ)*10^40 ≤ 2^140 := by norm_num
  unfold limitSize tier
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine le_trans (mul_le_mul_of_nonneg_right ht (by positivity)) ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold lag; unfold Big at h; omega)

theorem late_rate (h : Big n) (he : ¬early ρ n) :
    rate ρ n + 1 ≤ demand n / 8 := by
  have hn : (10:ℝ)^12 ≤ n := by exact_mod_cast h
  unfold rate demand
  unfold early at he
  linarith

theorem late_slope (h : Big n) (hρ : 0 ≤ ρ) :
    demand n + 10^7*(20*n) ≤ 10^7*rate ρ (lag n) := by
  have hn : (10:ℝ)^12 ≤ n := by exact_mod_cast h
  have ht : (n:ℝ) ≤ 8192*((lag n:ℝ)+1) := by
    exact_mod_cast (show n ≤ 8192*(lag n+1) by unfold lag; omega)
  unfold demand rate
  linarith


end Vortex

end Sheet
end Half
