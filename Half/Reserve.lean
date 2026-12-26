module

public import Half.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! The rectangle height pays for the aspect error, and the tail pays for its area. -/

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


def allowance (a k : ℕ) := 1/(scale a k:ℝ)^240
def cap (k : ℕ) := 1 / (tier k:ℝ)^40
def bill (a k : ℕ) := 1/(scale a k:ℝ)^100

theorem lower_power {x : ℝ} (hx : 10^6 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    10^6 ≤ x^n := hx.trans (le_self_pow₀ (by linarith) (by omega))

theorem reserve_scalar {x u v : ℝ} (hx : 10^6 ≤ x)
    (hu' : u ≤ x^2) (hv : 0 ≤ v) (hv' : v ≤ x^5) :
    2000*u*v/(x^900*2) + v*(x^900*2)*(1/x^2000) ≤ (1/x^240)^3 := by
  have hp : 0 < x := by linarith
  have he : 2000*u*v/(x^900*2) ≤ (1/x^240)^3/2 := by
    refine le_trans (b:=2000*x^2*x^5/(x^900*2)) (by gcongr) ?_
    rw [div_pow,← pow_mul,one_pow,show 240*3=720 by decide]
    field_simp
    linarith [lower_power hx (by decide : 1 ≤ 173)]
  have ht : v*(x^900*2)*(1/x^2000) ≤ (1/x^240)^3/2 := by
    refine le_trans (b:=x^5*(x^900*2)*(1/x^2000)) (by gcongr) ?_
    rw [div_pow,← pow_mul,one_pow,show 240*3=720 by decide]
    field_simp
    linarith [lower_power hx (by decide : 1 ≤ 375)]
  linarith

theorem span_real (k : ℕ) : (span k:ℝ) ≤ (tier k:ℝ)^5 := by
  exact_mod_cast (show span k ≤ tier k^5 by have := span_le k; omega)

omit [NeZero m] in
theorem reserve (hc : cold ρ a) (h : m = span k*j) (hl : l = anchor a k*2) (hm : l ≤ m) :
    shape ρ m l + m*l*Real.exp (1-rate ρ k) ≤ j * allowance a k ^3 := by
  have hw : (span k:ℝ) ≤ (scale a k:ℝ)^5 :=
    (span_real k).trans (pow_le_pow_left₀ (by positivity) (scale_le a k) _)
  have ht := reserve_scalar ((tier_large' k).trans (scale_le a k))
    (scale_temp hc k) (Nat.cast_nonneg _) hw
  have hh : (l:ℝ) = (scale a k:ℝ)^900 * 2 := by
    rw [hl,Nat.cast_mul,Nat.cast_ofNat]
    exact congrArg (· * (2:ℝ)) (Nat.cast_pow (scale a k) 900)
  refine (add_le_add (shape_price hc.pos.le hm)
    (mul_le_mul_of_nonneg_left (exp_tail hc k) (by positivity : (0:ℝ) ≤ ↑m*l))).trans ?_
  rw [hh,h,Nat.cast_mul,allowance]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg j))
  exact le_of_eq (by ring)


end Vortex

end Sheet
end Half
