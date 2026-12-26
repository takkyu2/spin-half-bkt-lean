module

public import Half.Phases
public import Half.Static
public import QXY.Statements
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Simultaneous statements for thermodynamics, ordered limits and the explicit low-temperature ray. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

open Real

variable {b : ℝ}

set_option exponentiation.threshold 8000

open Spec

theorem thermal_proof (hb : 0 < b) : Thermal b := by
  have h : 0 ≤ b*(1/2) := by positivity
  intro n
  refine ⟨Z_pos (by norm_num) hb.le 0 n,fun i => ⟨zero_angle ..,
    fun θ => ⟨twistedH_self ..,twistedZ_pos ..,twistedZ_complex ..⟩,
    logTwist_stationary h ..,logTwist_curvature h ..,
    D_pos (by norm_num) hb ..,(D_range (by norm_num) hb.le ..).2,
    D_le_U (by norm_num) hb.le ..,kinetic hb.le n i⟩,fun f => ⟨?_,?_,?_⟩,?_,?_⟩
  · rw [probe_eq,zero_smul,show tag (0 : Bond n → ℝ) = neutral _ from tag_zero,← freeZ_eq,square_free,div_eq_mul_inv,one_div]
  · intro t
    rw [peierls_eq,probe_eq]
    exact ⟨network_hermitian _ _ (grid_noloop n n) (tag_paired _),
      netZ_pos _ _ (grid_noloop n n) (tag_paired _),
      netZ_complex _ _ (grid_noloop n n) (tag_paired _)⟩
  · rw [curvature_eq]
    exact probe_curve b f
  · rw [F_eq]
    exact Clock.zero_F hb.le n
  rw [F_eq]
  exact Clock.F_bounds hb.le n

theorem ordered_proof (hb : 0 < b) : Ordered b := by
  rw [Ordered,F_eq,transverseLimit_eq hb,planeF_eq]
  exact ⟨fun q hq => ⟨⟨Clock.Wave.pick q,Clock.Wave.pick_allowed q,Clock.Wave.pick_limit q⟩,
    fun _ _ => Clock.nonzero_limit hb hq⟩,Clock.plane_order hb,Clock.ordered_limit hb,
    Clock.tr_bounds hb⟩

theorem split_proof (hb : 0 < b) (hz : μ b = 0) : Split b := by
  refine ⟨ordered_proof hb,fun i => ?_⟩
  rw [F_eq,transverseLimit_eq hb]
  exact ⟨(Clock.even_bounds hb hz i).1,(Clock.even_bounds hb hz i).2,
    Clock.separation hb hz i,Clock.minimum_gap hb hz i⟩

theorem quantitative_proof (h : 2^3502 ≤ b) : Quantitative b := by
  have hb : 0 < b := lt_of_lt_of_le (by positivity) h
  have he : c₀ = slope₀/2 := by norm_num [c₀,slope₀]
  rw [Quantitative,he,transverseLimit_eq hb]
  refine ⟨by positivity,slope₀_bound,(cold_stiffness h false).2.1,
    by linarith only [cold_log h],fun i => ⟨(cold_stiffness h i).1,(cold_stiffness h i).2.2,?_⟩⟩
  filter_upwards [(paid_boxes h).1] with j hj
  rw [twist,square_box,square_free,show b*(1/2) = b/2 by ring,
    ← Arcs.work_ratio,Real.exp_le_exp]
  linarith only [hj]

end Half
