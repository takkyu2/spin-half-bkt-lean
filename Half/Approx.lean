module

public import Half.SpotLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Approximation of thermodynamic limits by a family of local characteristics. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}


theorem approx_limit {u : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ v : ℕ → ℝ, (∃ x, Tendsto v atTop (𝓝 x)) ∧
      ∀ᶠ i in atTop, dist (u i) (v i) ≤ ε) : ∃ x, Tendsto u atTop (𝓝 x) := by
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε he => ?_
  obtain ⟨v,⟨x,hv⟩,hu⟩ := h (ε/4) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hu.and (Metric.tendsto_nhds.mp hv (ε/4) (by positivity)))
  refine ⟨N,fun i hi j hj => ?_⟩
  obtain ⟨ha,hb⟩ := hN i hi
  obtain ⟨hc,hd⟩ := hN j hj
  rw [Real.dist_eq] at ha hb hc hd ⊢
  rw [abs_lt] at hb hd ⊢
  rw [abs_le] at ha hc
  constructor <;> linarith

theorem quartic (hc : 0 ≤ c) {f : Edge n p → ℝ} {B : ℝ}
    (hh : ∀ᶠ k in atTop, avg c n p k (fun a => linear f a ^ 4) ≤ B) (t : ℝ) :
    response c f * t^2 / 2 - B*t^4 ≤ loss c f t ∧
    loss c f t ≤ response c f * t^2 / 2 := by
  have hl : Tendsto (fun k => avg c n p k (fun a => 1 - Real.cos (t * linear f a))) atTop
      (𝓝 (loss c f t)) := by
    have h := (avg_one c n p).sub ((cosine c (t • f)).div_const (freeZ 0 c n p))
    simpa only [avg_def,total,mul_sub,sum_sub_distrib,sub_div,linear_scale,loss] using h
  have ht := (second hc f).const_mul (t^2/2)
  rw [show response c f*t^2/2 = t^2/2*response c f by ring]
  constructor
  · refine le_of_tendsto_of_tendsto (ht.sub_const _) hl ?_
    filter_upwards [hh] with k hk
    have h := mono hc (F := fun a => t^2/2 * linear f a ^ 2 - t^4 * linear f a ^ 4)
      (G := fun a => 1 - Real.cos (t * linear f a)) (k := k)
      (fun a => by nlinarith only [(cosine_error (t * linear f a)).1])
    rw [avg_sub,avg_mul,avg_mul] at h
    linarith only [h,mul_le_mul_of_nonneg_left hk (show 0 ≤ t^4 by positivity)]
  refine le_of_tendsto_of_tendsto' hl ht fun k => ?_
  rw [← avg_mul]
  exact mono hc fun a => by nlinarith only [(cosine_error (t * linear f a)).2]

theorem response_limit (hc : 0 ≤ c) (f : (n : ℕ) → Edge n n → ℝ)
    (hl : ∀ t, ∃ x, Tendsto (fun n => loss c (f n) t) atTop (𝓝 x))
    {B : ℝ} (hh : ∀ n, ∀ᶠ k in atTop, avg c n n k (fun a => linear (f n) a ^ 4) ≤ B) :
    ∃ x, Tendsto (fun n => response c (f n)) atTop (𝓝 x) := by
  refine approx_limit fun ε he => ?_
  obtain ⟨z,hz,h⟩ := exists_pos_mul_lt he (2*B)
  let t := Real.sqrt z
  have hpos : 0 < t := by unfold t; positivity
  have ht : 2 * B * t^2 < ε := by rwa [show t^2 = z from Real.sq_sqrt hz.le]
  obtain ⟨x,hx⟩ := hl t
  refine ⟨fun i => 2 * loss c (f i) t / t^2,⟨_,(hx.const_mul 2).div_const _⟩,
    Eventually.of_forall fun i => ?_⟩
  obtain ⟨hl,hu⟩ := quartic hc (hh i) t
  rw [Real.dist_eq,abs_le]
  have hp := pow_pos hpos 2
  constructor <;> field_simp <;>
    linarith only [hl,hu,mul_lt_mul_of_pos_right ht hp,mul_pos he hp]


end Clock
end Half
