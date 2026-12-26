module

public import Half.CorrelationLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Pointwise positivity on the entire plane and a common graph distance for the two bounds. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

open Real

variable {b : ℝ}

set_option exponentiation.threshold 8000

open Spec

theorem eta_pos (hb : 0 < b) : 0 < eta b := by unfold eta; positivity

theorem power_graph (hb : 0 < b) {n : ℕ} (x : Site n) :
    green b x ≤ (1+(graphDist x:ℝ)) ^ (-eta b) := by
  have he : exponent 0 (1/2) b / 2 = eta b := by
    rw [exponent,eta,show cap 0 = 1 by norm_num [cap,spin]]
    field_simp
    ring
  simpa only [green,show cap 0 = 1 by norm_num [cap,spin],one_pow,one_mul,he,graphDist,graphRadius]
    using graph_upper (by norm_num : 0 ≤ (1:ℝ)/2) hb.le 0 x

theorem plane_graph (hb : 0 < b) (z : ℤ × ℤ) :
    plane b z ≤ (1+(taxicab z:ℝ)) ^ (-eta b) := by
  apply le_of_tendsto (plane_limit hb z)
  filter_upwards [eventually_ge_atTop (2*taxicab z)] with n hn
  have h (k : ℕ) (hk : k ≤ taxicab z) : rad (k:Coord n) = k := by
    rw [rad,ZMod.val_natCast_of_lt (by unfold side; omega),min_eq_left (by unfold side; omega)]
  rw [green_pm]
  refine (power_graph hb _).trans_eq ?_
  rw [graphDist,atRect,h _ (Nat.le_add_right _ _),h _ (Nat.le_add_left _ _)]
  rfl

theorem plane_pos (hb : 0 < b) (z : ℤ × ℤ) : 0 < plane b z := by
  let j := z.1.natAbs
  let k := z.2.natAbs
  let c := b*(1/2)
  have hh (n : ℕ) : equalCorr 0 c 0 (pointX n j) * equalCorr 0 c 0 (pointX n k) ≤
      linkCost 0 * (2 * green b (imagePt n z)) := by
    let x := atRect n n (j,k)
    have he : equalCorr 0 c (pointX n j) x = equalCorr 0 c 0 (pointX n k) := by
      rw [equal_difference,show x - pointX n j = (0,(k:Coord n)) by
        ext <;> simp [x,atRect,pointX],equal_swap]; rfl
    rw [← he,green_pm,green,← G_equal]
    exact join_equal (by unfold c; positivity) 0 0 (pointX n j) x
  have hl := le_of_tendsto_of_tendsto' ((axis_limit hb j).mul (axis_limit hb k))
    (((plane_limit hb z).const_mul 2).const_mul (linkCost 0)) hh
  have hu : 0 < linkCost 0 * (2 * plane b z) :=
    lt_of_lt_of_le (by have := axis_pos hb j; have := axis_pos hb k; positivity) hl
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hu (link_pos 0).le) (by norm_num)

end Half
