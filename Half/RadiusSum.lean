module

public import QXY.Across
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Summable radial weights on the cycle, with constants independent of the side. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Kubo

open Matrix NormedSpace
open scoped Matrix.Norms.Operator
variable {n k : ℕ} {b c q r : ℝ}


def moment (r : ℝ) (k : ℕ) (s : ℕ) := (s:ℝ)^k * Real.exp (-r*s)
def allowance (r : ℝ) (k : ℕ) := 2 * ∑' s, moment r k s

theorem moment_nn (r : ℝ) (k s : ℕ) : 0 ≤ moment r k s := by unfold moment; positivity

theorem allowance_nn (r : ℝ) (k : ℕ) : 0 ≤ allowance r k :=
  mul_nonneg (by norm_num) (tsum_nonneg (moment_nn r k))

theorem sum_moment (hr : 0 < r) (k n : ℕ) :
    ∑ x : Coord n, moment r k (rad x) ≤ allowance r k := by
  have he : Summable (moment r k) := Real.summable_pow_mul_exp_neg_nat_mul k hr
  have hu (g : Coord n → ℕ) (hg : Function.Injective g) :
      ∑ x, moment r k (g x) ≤ ∑' s, moment r k s := by
    have h := he.sum_le_tsum (univ.image g) (fun i _ => moment_nn r k i)
    rw [sum_image (fun _ _ _ _ h => hg h)] at h
    exact h
  have hv : Function.Injective (fun x : Coord n => x.val) :=
    fun x y h => by simpa using congrArg (fun m : ℕ => (m:Coord n)) h
  have hw : Function.Injective (fun x : Coord n => side n - x.val) := by
    intro x y h
    apply hv
    have := x.val_lt
    have := y.val_lt
    dsimp at *
    omega
  rw [allowance,two_mul]
  refine le_trans ?_ (add_le_add (hu _ hv) (hu _ hw))
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rcases min_choice x.val (side n - x.val) with h|h
  · rw [rad,h]; exact le_add_of_nonneg_right (moment_nn ..)
  rw [rad,h]; exact le_add_of_nonneg_left (moment_nn ..)

end Kubo
end Half
