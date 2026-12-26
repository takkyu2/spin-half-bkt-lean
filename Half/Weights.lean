module

public import Half.BoxRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Complementary geometric weights for the two quadratic terms. -/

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

namespace Box

local notation "Sites" => Modes.R

variable [NeZero n] [NeZero p] {Ω : Type} [Fintype Ω] {P : Mass Ω}
  (h : m = q*n) (k' : l = q*p) {C V : ℝ}


def coin (i j : ℕ) := ((9/10:ℝ)^i+(9/10:ℝ)^j)/10^5

def xrate (q : ℕ) := (10:ℝ)^78/q

def vrate (q : ℕ) (y : ℝ) := q/(10^66*y^2)

theorem coin_pos (i j : ℕ) : 0 < coin i j := by unfold coin; positivity

theorem coin_large (i j : ℕ) : 1 ≤ 10^10 * coin i j ^ 2 * (2:ℝ)^i := by
  have hh : ((9/10:ℝ)^i)^2 * (2:ℝ)^i ≥ 1 := by
    rw [← pow_mul,mul_comm i,pow_mul,← mul_pow]
    exact one_le_pow₀ (by norm_num)
  apply le_trans hh
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold coin
  have hi : 0 ≤ (9/10:ℝ)^i := by positivity
  have hj : 0 ≤ (9/10:ℝ)^j := by positivity
  nlinarith

theorem coin_small (i j : ℕ) : 1 ≤ 10^10 * coin i j ^ 2 * (2:ℝ)^j := by
  rw [show coin i j = coin j i by unfold coin; rw [add_comm]]
  exact coin_large j i

theorem coin_sum (N : ℕ) :
    ∑ i ∈ range N, coin i (N-i) ≤ 1/1000 := by
  have h : ∑ i ∈ range N, ((9/10:ℝ)^i+(9/10:ℝ)^(N-i)) ≤ 20 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_add_distrib,sum_range_succ',sum_range_succ]
      simp only [pow_succ,← Finset.sum_mul]
      have he (i) (hi : i ∈ range N) :
          (9/10:ℝ)^(N+1-i) = (9/10:ℝ)^(N-i)*(9/10) := by
        rw [show N+1-i=N-i+1 by have := mem_range.mp hi; omega,pow_succ]
      rw [sum_congr rfl he,← Finset.sum_mul]
      rw [sum_add_distrib] at ih
      norm_num
      linarith
  unfold coin
  rw [← Finset.sum_div]
  linarith

theorem matched (q : ℕ) [NeZero q] {y : ℝ} (hy : 0 < y) :
    (10:ℝ)^10 ≤ 4*y^2*xrate q*vrate q y := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  unfold xrate vrate
  field_simp
  norm_num

end Box

end Sheet
end Half
