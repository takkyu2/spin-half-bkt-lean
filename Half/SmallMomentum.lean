module

public import Half.Periodic
public import Half.SlopeDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! A uniform quadratic estimate at allowed momenta given exponential decay of the two currents. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Kubo

open Matrix NormedSpace
open scoped Matrix.Norms.Operator
variable {n k : ℕ} {b c q r : ℝ}

variable {A : ℝ}

def Major (c r A : ℝ) :=
  ∀ (n : ℕ) (x : Coord n), 0 < rad x → ∀ y : Coord n,
    |Clock.gamma c n n x y| ≤ A * Real.exp (-r * rad x) * moment r 0 (rad y)

theorem marginal_exp (h : Major c r A) (hr : 0 < r) (ha : 0 ≤ A) {x : Coord n}
    (hx : 0 < rad x) :
    |Clock.marginal c n x| ≤ A * Real.exp (-r * rad x) * allowance r 0 := by
  rw [Clock.marginal]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun y _ => h n x hx y).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_moment hr ..) (by positivity)

open Clock.Wave

theorem periodic_loss (hq : allowed n q) (x : Coord n) :
    |cs q x.val - 1| ≤ q^2 * (rad x:ℝ)^2 := by
  have hh : cs q (rad x) = cs q x.val := by
    unfold rad
    rcases min_choice x.val (side n-x.val) with he|he
    · rw [he]
    rw [he]
    exact cs_mirror hq x.val_lt.le
  rw [← hh,cs,abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
  linarith only [cost_cos (q*(rad x:ℝ)),sq_nonneg (q*(rad x:ℝ))]

theorem weighted_entry (h : Major c r A) (hr : 0 < r) (ha : 0 ≤ A)
    (hq : allowed n q) (x : Coord n) :
    |(cs q x.val - 1)*Clock.marginal c n x| ≤
      (A * allowance r 0 * q^2) * moment r 2 (rad x) := by
  rw [abs_mul]
  rcases (Nat.zero_le (rad x)).eq_or_lt with hx|hx
  · have he : |cs q x.val - 1| = 0 := by
      apply le_antisymm ((periodic_loss hq x).trans ?_) (abs_nonneg _)
      rw [← hx]; norm_num
    rw [he,zero_mul,← hx]; norm_num [moment]
  refine le_trans (mul_le_mul (periodic_loss hq x) (marginal_exp h hr ha hx) (abs_nonneg _)
    (by positivity)) (le_of_eq ?_)
  unfold moment; ring

theorem quadratic (hc : 0 ≤ c) (h : Major c r A) (hr : 0 < r) (ha : 0 ≤ A) (hq : allowed n q) :
    |Clock.transverse c n q - Clock.transverse c n 0| ≤
      A * allowance r 0 * allowance r 2 * q^2 := by
  have hz : allowed n 0 := ⟨0,by simp⟩
  have hu : cs 0 = fun _ => 1 := by funext; simp [cs]
  rw [← square,← square,series hc hq,series hc hz,← sum_sub_distrib]
  simp only [hu,← sub_mul]
  refine (abs_sum_le_sum_abs ..).trans
    ((sum_le_sum fun x _ => weighted_entry h hr ha hq x).trans ?_)
  rw [← Finset.mul_sum]
  exact le_trans (mul_le_mul_of_nonneg_left (sum_moment hr ..)
    (by have := allowance_nn r 0; positivity)) (le_of_eq (by ring))

end Kubo
end Half
