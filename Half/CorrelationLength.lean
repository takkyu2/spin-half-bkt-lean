module

public import Half.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The twist mass is exactly the usual inverse axial correlation length. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

variable {b r s : ℝ}

theorem beat_linear (h : r < s) (A : ℝ) :
    ∀ᶠ k : ℕ in atTop, A * ((k:ℝ)+1) * Real.exp (-s*k) < Real.exp (-r*k) := by
  have hv := Real.exp_pos (r-s)
  have hw := Real.exp_lt_one_iff.mpr (show r-s < 0 by linarith)
  have hu := tendsto_pow_const_mul_const_pow_of_lt_one 1 hv.le hw
  have ht : Tendsto (fun k : ℕ => A * (((k:ℝ)+1) * (Real.exp (r-s))^k)) atTop (𝓝 0) := by
    simpa only [pow_one,zero_add,mul_zero,add_mul,one_mul] using
      ((hu.add (tendsto_pow_atTop_nhds_zero_of_lt_one hv.le hw)).const_mul A)
  filter_upwards [ht.eventually_lt_const zero_lt_one] with k hk
  rw [← div_lt_one (Real.exp_pos _),mul_div_assoc,← Real.exp_sub,
    show -s*k - -r*(k:ℝ) = k * (r-s) by ring,Real.exp_nat_mul,mul_assoc]
  exact hk

theorem exponential_axis (hb : 0 < b) (h : r < μ b) :
    ∃ s C : ℝ, r < s ∧ 0 < C ∧ ∀ k : ℕ, axisPlane b k ≤ C * Real.exp (-s*k) := by
  by_cases hr : r < 0
  · refine ⟨0,1,hr,one_pos,fun k => ?_⟩
    rw [neg_zero,zero_mul,Real.exp_zero,mul_one]
    exact (plane_power hb (k,0)).trans (Real.rpow_le_one_of_one_le_of_nonpos
      (by simp) (neg_nonpos.mpr (exponent_pos (by norm_num) hb.le 0).le))
  obtain ⟨s,hs,hs'⟩ := exists_between h
  obtain ⟨C,hC,he⟩ := plane_exp hb ((le_of_not_gt hr).trans_lt hs) hs'
  refine ⟨s,C,hs,hC,fun k => ?_⟩
  simpa [axisPlane,maxNorm] using he (k,0)

theorem mass_identity (hb : 0 < b) :
    Tendsto (fun k : ℕ => -Real.log (plane b (k,0)) / k) atTop (𝓝 (μ b)) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨s,C,hs,hC,he⟩ := exponential_axis hb hr
    filter_upwards [beat_linear hs C,eventually_gt_atTop (0:ℕ)] with k hk h₀
    change r < -Real.log (axisPlane b k) / (k:ℝ)
    rw [lt_div_iff₀ (by positivity),lt_neg,← neg_mul,Real.log_lt_iff_lt_exp (axis_pos hb k)]
    refine (he k).trans_lt (lt_of_le_of_lt ?_ hk)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le (by simp)) (Real.exp_pos _).le
  intro s hs
  let A := 2 * shellCost 0 (b*(1/2))
  have ha : 0 < A := mul_pos (by norm_num) (shell_pos ..)
  filter_upwards [beat_linear hs (Real.exp (μ b) * A),eventually_gt_atTop (0:ℕ)] with k hk h₀
  change -Real.log (axisPlane b k) / (k:ℝ) < s
  rw [div_lt_iff₀ (by positivity),neg_lt,← neg_mul,Real.lt_log_iff_exp_lt (axis_pos hb k)]
  apply lt_of_mul_lt_mul_left _ (mul_nonneg ha.le (by positivity : 0 ≤ (k:ℝ)+1))
  refine lt_of_lt_of_le ?_ (plane_axis_lower hb k)
  rw [show -(μ b)*(k+1:ℝ) = -(μ b)*k - μ b by ring,Real.exp_sub,
    lt_div_iff₀ (Real.exp_pos _)]
  linarith only [hk]

end Half
