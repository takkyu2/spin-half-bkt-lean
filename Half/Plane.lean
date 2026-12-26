module

public import Half.Geometric
public import Half.Diagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The full plane two-point function, taking all periods to infinity at fixed temperature. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

variable {n : ℕ} {b c : ℝ}

theorem ref_converges (hc : 0 ≤ c) (d : Lattice) :
    ∃ r : ℝ, Tendsto (fun j => scalar (refSide j) c d) atTop (𝓝 r) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_summable_dist
  have h := step_range hc
  apply Summable.of_norm_bounded_eventually
    ((summable_geometric_of_lt_one h.1.le h.2).mul_left (weight c))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop d.1,eventually_ge_atTop d.2] with j hj hk
  rw [Real.norm_of_nonneg dist_nonneg,dist_comm]
  exact ref_comparison hc hj hk (by rw [next_ref]; omega) (next_ref j).le

theorem scalar_converges (hc : 0 ≤ c) (d : Lattice) :
    ∃ r : ℝ, Tendsto (fun n => scalar n c d) atTop (𝓝 r) := by
  obtain ⟨r,h⟩ := ref_converges hc d
  have h₁ := h.comp scale_tends
  have hq := step_range hc
  have h₂ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).const_mul
    (weight c)).comp scale_tends
  rw [mul_zero] at h₂
  refine ⟨r,Metric.tendsto_atTop.mpr ?_⟩
  intro ε he
  have hl : ∀ᶠ n in atTop, dist (scalar n c d) r < ε := by
    filter_upwards [scale_tends.eventually (eventually_ge_atTop d.1),
      scale_tends.eventually (eventually_ge_atTop d.2),h₂.eventually_lt_const (half_pos he),
      (Metric.tendsto_nhds.mp h₁ _ (half_pos he))] with m hu hv hw hx
    obtain ⟨ha,hb⟩ := scale_interval m
    have ht := (ref_comparison hc hu hv ha hb).trans_lt hw
    exact (dist_triangle _ (scalar (refSide (scaleOf m)) c d) _).trans_lt
      (by dsimp only [Function.comp_apply] at hx; linarith only [ht,hx])
  exact eventually_atTop.mp hl

theorem erase_sign (c : ℝ) (x : Coord n) (y : ℤ) :
    equalCorr 0 c 0 (x,(y:Coord n)) = equalCorr 0 c 0 (x,(y.natAbs:Coord n)) := by
  rcases Int.natAbs_eq y with h|h
  · rw [show (y:Coord n) = ↑y.natAbs by simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → Coord n) h]
  rw [show (y:Coord n) = -(↑y.natAbs:Coord n) by simpa only [Int.cast_neg,Int.cast_natCast] using congrArg (Int.cast : ℤ → Coord n) h]
  exact (equal_reflect ..).symm

theorem green_scalar (n : ℕ) (b : ℝ) (z : ℤ × ℤ) :
    2 * green b (imagePt n z) = scalar n (b*(1/2)) (z.1.natAbs,z.2.natAbs) := by
  rw [green,← G_equal,imagePt,erase_sign,equal_swap,Prod.swap_prod_mk,erase_sign,
    equal_swap,Prod.swap_prod_mk]
  rfl

theorem plane_limit (hb : 0 < b) (z : ℤ × ℤ) :
    Tendsto (fun n => green b (imagePt n z)) atTop (𝓝 (plane b z)) := by
  have hc : 0 ≤ b*(1/2) := by positivity
  obtain ⟨r,h⟩ := scalar_converges hc (z.1.natAbs,z.2.natAbs)
  have ht : Tendsto (fun n => green b (imagePt n z)) atTop (𝓝 (r/2)) := by
    refine (h.div_const 2).congr' (Eventually.of_forall fun n => ?_)
    rw [← green_scalar]
    ring
  rwa [plane,ht.limUnder_eq]

theorem plane_lower (hb : 0 < b) (h : μ b = 0) (z : ℤ × ℤ) :
    linearFloor b / ((taxicab z:ℝ)+1) ≤ plane b z := by
  apply ge_of_tendsto (plane_limit hb z)
  apply Eventually.of_forall
  intro n
  have hl' := linear_lower hb h (atRect n n (z.1.natAbs,z.2.natAbs))
  have hd (k : ℕ) : rad (k:Coord n) ≤ k :=
    (min_le_left ..).trans (by rw [ZMod.val_natCast]; exact Nat.mod_le ..)
  have hh : graphDist (atRect n n (z.1.natAbs,z.2.natAbs)) ≤ taxicab z :=
    Nat.add_le_add (hd _) (hd _)
  refine (div_le_div_of_nonneg_left (linearFloor_pos hb).le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hh 1)).trans (hl'.trans ?_)
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [green,← G_equal,green_scalar]
  exact le_rfl

end Half
