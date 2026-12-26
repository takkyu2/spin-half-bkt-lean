module

public import Half.Thesis
public import Half.HighResponse
import Mathlib.Tactic.NormNum

/-! Proofs for every named statement, independent of the problem module. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
namespace Half
open QXY Spec

theorem microscopic : Microscopic :=
  microscopic_proof

theorem thermal_response : ∀ b : ℝ, 0 < b → Thermal b :=
  fun _ => thermal_proof

theorem mass_criterion : isThreshold alpha ∧ (∀ x, isThreshold x → x = alpha) ∧
    IsOpen {b | 0 < b ∧ 0 < μ b} ∧ ∀ b : ℝ, 0 < b → Criterion b :=
  ⟨alpha_spec,fun _ h => threshold_unique h alpha_spec,mass_open (by norm_num) 0 false,
    fun _ => criterion_proof⟩

theorem plane_power_law : ∀ b : ℝ, 0 < b → PowerBounds b :=
  fun _ => power_proof

theorem phase_dichotomy : ∀ b : ℝ, 0 < b →
    (Short b ∨ Algebraic b) ∧ ¬(Short b ∧ Algebraic b) ∧
    (Short b ↔ 0 < μ b) ∧ (Algebraic b ↔ μ b = 0) :=
  fun _ hb => ⟨phase_proof hb,fun h => h.1.1.ne' h.2.1,
    ⟨fun h => h.1,short_proof hb⟩,⟨fun h => h.1,algebraic_proof hb⟩⟩

theorem high_temperature : ∀ b : ℝ, 0 < b → b ≤ 897/2500 → Short b :=
  fun _ => hot_proof

theorem cold_ray : ∀ b : ℝ, 2^3502 ≤ b → Algebraic b :=
  fun _ => cold_proof

theorem bkt_endpoints : Edges :=
  edge_proof

theorem ordered_response : ∀ b : ℝ, 0 < b → Ordered b :=
  fun _ => ordered_proof

theorem stiffness_gap : ∀ b : ℝ, 0 < b → μ b = 0 → Split b :=
  fun _ => split_proof

theorem quantitative_stiffness : ∀ b : ℝ, 2^3502 ≤ b → Quantitative b :=
  fun _ => quantitative_proof

theorem massive_response : ∀ b : ℝ, 0 < b →
    (Short b ↔ transverseLimit b = 0) ∧ (Algebraic b ↔ 0 < transverseLimit b) ∧
    (Short b → (∃ C : ℝ, 0 < C ∧ ∀ n q, allowed n q → |F b n q - F b n 0| ≤ C*q^2) ∧
      ∀ (ν : ℕ → ℕ) (f : ℕ → ℝ), Tendsto ν atTop atTop → Tendsto f atTop (𝓝 0) →
        (∀ᶠ j in atTop, allowed (ν j) (f j)) → Tendsto (fun j => F b (ν j) (f j)) atTop (𝓝 0)) := by
  intro b hb
  refine ⟨⟨high_limit hb,fun h => (phase_proof hb).resolve_right fun ha =>
    (positive_transverse hb ha.1).ne' h⟩,
    ⟨fun ha => positive_transverse hb ha.1,fun h =>
      (phase_proof hb).resolve_left fun hs => h.ne' (high_limit hb hs)⟩,
    fun hs => ⟨response_const hb hs,fun _ _ => joint_high_limit hb hs⟩⟩

end Half
