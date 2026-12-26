module

public import Half.ArcYoung
public import Half.Probe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp

/-! Logarithmic quarter turn cost and the curvature, on any torus. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Arcs

open Matrix

variable {Ω Λ X : Type} [Fintype X] [DecidableEq X]


open Real
variable {c t : ℝ} {n p : ℕ}

def work (c : ℝ) (n p : ℕ) :=
  log (freeZ 0 c n p / boxZ 0 c n p (π/2) 0)

theorem work_eq (c : ℝ) (n p : ℕ) :
    exp (work c n p) * boxZ 0 c n p (π/2) 0 = freeZ 0 c n p := by
  rw [work,exp_log (div_pos (freeZ_pos ..) (boxZ_pos ..)),div_mul_cancel₀ _ (boxZ_pos ..).ne']

theorem work_ratio (c : ℝ) (n p : ℕ) :
    exp (-work c n p) = boxZ 0 c n p (π/2) 0 / freeZ 0 c n p := by
  rw [work,exp_neg,exp_log (div_pos (freeZ_pos ..) (boxZ_pos ..)),inv_div]

theorem work_le (hc : 0 ≤ c) (n p : ℕ) (ht : 1/2 ≤ cos (t/2)) :
    boxZ 0 c n p t 0 / freeZ 0 c n p ≤ exp (-(share t * work c n p)) := by
  let u := work c n p
  have hu : exp (share t*u) * (factor n p c * boxZ 0 c n p t 0) ≤
      (1-share t)*(factor n p c * boxZ 0 c n p 0 0) +
      share t * exp u * (factor n p c * boxZ 0 c n p (π/2) 0) :=
    le_of_tendsto_of_tendsto' ((approx_limit n p c t).const_mul _)
      (((approx_limit n p c 0).const_mul _).add ((approx_limit n p c _).const_mul _))
        fun k => (finite_coins hc n p k).young ht u
  rw [show share t * exp u * (factor n p c * boxZ 0 c n p (π/2) 0) =
      share t * (factor n p c * freeZ 0 c n p) by
        rw [← work_eq c n p]; unfold u; ring,← freeZ] at hu
  have hp : 0 < factor n p c := by unfold factor; positivity
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _),div_mul_eq_mul_div,div_le_iff₀ (freeZ_pos ..),one_mul]
  apply le_of_mul_le_mul_left _ hp
  unfold u at hu
  linarith only [hu]

theorem curvature_compare {f g : ℝ → ℝ} {x y : ℝ} (hf : Curvature f x) (hg : Curvature g y)
    (hle : ∀ᶠ t in 𝓝[>] 0, f t ≤ g t) : x ≤ y := by
  obtain ⟨h₀,w,hw,hh,hd⟩ := hg.sub hf
  by_contra! hn
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), w t < 0 ∧ f t ≤ g t := by
    filter_upwards [hd.tendsto_slope_zero_right.eventually (gt_mem_nhds (sub_neg.mpr hn)),
      self_mem_nhdsWithin,hle] with t ht hpos ht'
    simp only [zero_add,hw,sub_zero,smul_eq_mul] at ht
    exact ⟨neg_of_mul_neg_right ht (inv_nonneg.mpr (le_of_lt (show 0 < t from hpos))),ht'⟩
  obtain ⟨u,hu,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨v,hv,hv'⟩ := exists_between (show 0 < u from hu)
  have ha : Continuous (fun t => g t - f t) := continuous_iff_continuousAt.mpr fun x =>
    (hh x).continuousAt
  obtain ⟨z,hz,hw'⟩ := exists_hasDerivAt_eq_slope _ w hv ha.continuousOn (fun t _ => hh t)
  have hneg := (he (show z ∈ Set.Ioo 0 u from ⟨hz.1,hz.2.trans hv'⟩)).1
  simp only [hw',h₀,sub_zero] at hneg
  exact hneg.not_ge (div_nonneg (sub_nonneg.mpr (he ⟨hv,hv'⟩).2) hv.le)

end Arcs
end Half
