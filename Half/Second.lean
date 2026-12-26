module

public import Half.Probe
public import Half.Expectation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite-volume interchange of the clock limit and curvature using both signs of the real tilt. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

theorem cosine_error (u : ℝ) : u^2/2 - u^4 ≤ 1 - Real.cos u ∧ 1 - Real.cos u ≤ u^2/2 := by
  constructor
  · by_cases h : |u| ≤ 1
    · have he := (abs_le.mp (Real.cos_bound h)).2
      rw [show |u|^4 = u^4 by rw [show (4 : ℕ) = 2*2 by decide,pow_mul,pow_mul,sq_abs]] at he
      nlinarith only [he,sq_nonneg (u^2)]
    have hu : 1 ≤ u^2 := by nlinarith only [not_le.mp h,sq_abs u]
    nlinarith only [hu,Real.cos_le_one u]
  linarith only [cost_cos u]

theorem from_curvature {r : ℝ} {f : ℝ → ℝ} (hf : Curvature f r)
    {L : ℕ → ℝ → ℝ} {v : ℕ → ℝ} {B : ℝ}
    (hl : ∀ t, Tendsto (fun k => L k t) atTop (𝓝 (f t)))
    (hu : ∀ᶠ k in atTop, ∀ t, v k * t^2 / 2 - B*t^4 ≤ L k t ∧ L k t ≤ v k*t^2/2) :
    Tendsto v atTop (𝓝 r) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    by_contra he
    apply ha.not_ge
    apply hf.compare (parabola a 0)
    intro t
    by_contra! h
    apply he
    filter_upwards [hu,(hl t).eventually_const_lt h] with k hk hlk
    by_contra! hv
    linarith only [hlk,(hk t).2,mul_le_mul_of_nonneg_right hv (sq_nonneg t)]
  intro a ha
  by_contra he
  apply ha.not_ge
  apply (parabola a (-B)).compare hf
  intro t
  by_contra! h
  apply he
  filter_upwards [hu,(hl t).eventually_lt_const h] with k hk hlk
  by_contra! hv
  linarith only [hlk,(hk t).1,mul_le_mul_of_nonneg_right hv (sq_nonneg t)]

theorem fourth_bounded (hc : 0 ≤ c) (f : Edge n p → ℝ) :
    ∃ B : ℝ, ∀ᶠ k in atTop, avg c n p k (fun a => linear f a ^ 4) ≤ B := by
  have h := ((exp_limit c f).add (exp_limit c (-f))).const_mul 24
  exact ⟨_,(h.eventually_lt_const (lt_add_one _)).mono fun k hk =>
    (fourth_control hc f k).trans hk.le⟩

theorem second (hc : 0 ≤ c) (f : Edge n p → ℝ) :
    Tendsto (fun k => avg c n p k (fun a => linear f a ^ 2)) atTop (𝓝 (response c f)) := by
  obtain ⟨B,hB⟩ := fourth_bounded hc f
  apply from_curvature (curve c f) (L := fun k t => avg c n p k
    (fun a => 1 - Real.cos (t * linear f a))) (B := B)
  · intro t
    have h := (avg_one c n p).sub ((cosine c (t • f)).div_const (freeZ 0 c n p))
    simpa only [avg_def,total,mul_sub,sum_sub_distrib,sub_div,linear_scale,loss] using h
  filter_upwards [hB] with k hk
  intro t
  have hl := mono (F := fun a => (t^2/2) * linear f a ^ 2 - t^4 * linear f a ^ 4)
    (G := fun a => 1 - Real.cos (t * linear f a)) (n := n) (p := p) (k := k)
    hc (fun a => by nlinarith only [(cosine_error (t * linear f a)).1])
  have hu := mono (F := fun a => 1 - Real.cos (t * linear f a))
    (G := fun a => (t^2/2) * linear f a ^ 2) (n := n) (p := p) (k := k)
    hc (fun a => by nlinarith only [(cosine_error (t * linear f a)).2])
  rw [avg_sub,avg_mul,avg_mul] at hl
  rw [avg_mul] at hu
  constructor
  · linarith only [hl,mul_le_mul_of_nonneg_left hk (show 0 ≤ t^4 by positivity)]
  linarith only [hu]

theorem response_nn (hc : 0 ≤ c) (f : Edge n p → ℝ) : 0 ≤ response c f :=
  ge_of_tendsto (second hc f) (Eventually.of_forall fun _ => nn hc fun _ => sq_nonneg _)

def cov (c : ℝ) (f g : Edge n p → ℝ) :=
  (response c (f+g) - response c f - response c g)/2

theorem linear_add (f g : Edge n p → ℝ) (a : Web n p k) :
    linear (f+g) a = linear f a + linear g a := by simp [linear,add_mul,sum_add_distrib]

theorem mixed (hc : 0 ≤ c) (f g : Edge n p → ℝ) :
    Tendsto (fun k => avg c n p k (fun a => linear f a * linear g a)) atTop (𝓝 (cov c f g)) := by
  have h := (((second hc (f+g)).sub (second hc f)).sub (second hc g)).const_mul (2⁻¹)
  rw [cov,div_eq_inv_mul]
  refine h.congr' (Eventually.of_forall fun k => ?_)
  rw [← avg_sub,← avg_sub,← avg_mul]
  congr 1
  funext a
  rw [linear_add]
  ring

end Clock
end Half
