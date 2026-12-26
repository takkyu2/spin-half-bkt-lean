module

public import Half.Perimeter
public import Half.ColdRay
public import QXY.Transition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Endpoints of the fixed-spin phases in b = βJ. The positive-mass set need not be an interval. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

open Real

variable {b : ℝ}

set_option exponentiation.threshold 8000

open Spec

theorem power_proof (hb : 0 < b) : PowerBounds b :=
  ⟨eta_pos hb,fun _ x => ⟨G_pos (by norm_num) hb 0 x,power_graph hb x⟩,
    fun z => ⟨plane_limit hb z,plane_pos hb z,plane_graph hb z⟩,
    no_condensation (by norm_num) hb.le 0⟩

theorem short_proof (hb : 0 < b) (hm : 0 < μ b) : Short b := by
  refine ⟨hm,fun i => massive_vanish (by norm_num) hb ?_,fun r hr ht => ?_⟩
  · rw [mass_axis _ _ _ i false]
    exact hm
  obtain ⟨C,hC,h₁⟩ := massive (by norm_num) hb hr ht
  refine ⟨C,hC,?_,fun n => ⟨(h₁ n).1,fun i => ?_⟩⟩
  · intro z
    apply le_of_tendsto (plane_limit hb z)
    filter_upwards [radial z] with n hn
    rw [green_pm,← hn]
    exact (h₁ n).1 _
  change U _ _ _ _ _ ≤ _
  rw [U_axis _ _ _ _ i false]
  exact (h₁ n).2

theorem algebraic_proof (hb : 0 < b) (hz : μ b = 0) : Algebraic b :=
  ⟨hz,power_proof hb,⟨linearFloor b,linearFloor_pos hb,fun _ => linear_lower hb hz,plane_lower hb hz⟩,
    fun k i => ⟨alpha_spec.1,threshold_window.2,even_test hb hz k i⟩,
    fun n i => ⟨lt_trans (by norm_num) (all_test hb hz n i),all_test hb hz n i⟩⟩

theorem criterion_proof (hb : 0 < b) : Criterion b := by
  refine ⟨mass_nonneg (by norm_num) hb ..,axis_pos hb,mass_identity hb,fun i => ?_⟩
  rw [μ,mass_axis _ _ _ false i]
  exact ⟨bounded_rates (by norm_num) hb ..,fun _ => lt_mass_iff (by norm_num) hb,
    mass_zero_iff (by norm_num) hb,exact_rates (by norm_num) hb 0 i⟩

theorem hot_proof (hb : 0 < b) (h : b ≤ 897/2500) : Short b :=
  short_proof hb ((criterion_proof hb).1.lt_of_ne (Ne.symm (hot_ne hb h)))

theorem cold_proof (h : 2^3502 ≤ b) : Algebraic b :=
  algebraic_proof (lt_of_lt_of_le (by positivity) h) (cold_mass h)

theorem phase_proof (hb : 0 < b) : Short b ∨ Algebraic b :=
  ((criterion_proof hb).1.eq_or_lt).elim (fun h => Or.inr (algebraic_proof hb h.symm))
    (fun h => Or.inl (short_proof hb h))

theorem edge_proof : Edges := by
  let E := {b | 0 < b ∧ 0 < μ b}
  have ho : IsOpen E := mass_open (by norm_num) 0 false
  obtain ⟨u,v,hu,hv,hv',h₁,h₂,h₃,h₄⟩ :=
    two_edges (a:=897/2500) (b:=2^3502) ho (by norm_num)
      (fun t ht he => ⟨ht,(hot_proof ht he).1⟩)
      (fun t ht he => he.2.ne' (cold_mass ht))
  have hp : 0 < u := lt_trans (by norm_num) hu
  have ha (t : ℝ) (ht : 0 < t) (he : t ∉ E) : Algebraic t :=
    (phase_proof ht).resolve_left fun h => he ⟨ht,h.1⟩
  refine ⟨u,v,hu,hv,hv',fun t ht h => short_proof ht (h₁ t ht h).2,ha u hp h₂,
    fun t h => ha t (hp.trans_le (hv.trans h)) (h₃ t h),?_⟩
  intro s hs
  obtain ⟨t,h₅,h₆,h₇⟩ := h₄ s hs
  exact ⟨t,h₇.1,h₅,h₆,short_proof h₇.1 h₇.2⟩

end Half
