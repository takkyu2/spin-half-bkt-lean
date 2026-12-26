module

public import Half.Mass
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Scalar Gaussian integration for a finite measure. No independence of the measured variables. -/

@[expose] public section
noncomputable section

open Real Finset

namespace Half.Gauss

open MeasureTheory

variable {I : Type} [Fintype I] {c v k : ℝ}

theorem detour {a : ℝ} (ha : 0 ≤ a) (h : a ≤ 1/2) :
    √(π/(1-a)) ≤ exp a * √π := by
  have hp : 0 < 1-a := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt Real.pi_pos.le,sq,
    ← Real.exp_add,div_le_iff₀ hp]
  have he := Real.add_one_le_exp (a+a)
  have hh : 1 ≤ Real.exp (a+a) * (1-a) := by
    nlinarith [mul_le_mul_of_nonneg_right he hp.le,mul_le_mul_of_nonneg_left h ha]
  nlinarith [mul_le_mul_of_nonneg_right hh pi_pos.le]

theorem integrate (p X : I → ℝ) (hc : 0 ≤ c) (hv : 0 ≤ v) (hk : 0 ≤ k) (ht : 4*k*v ≤ 1/2)
    (h : ∀ t : ℝ, ∑ i, p i * exp (t * X i) ≤ c * exp (v * t^2)) :
    ∑ i, p i * exp (k * X i ^ 2) ≤ c * exp (4*k*v) := by
  let f (i : I) (t : ℝ) := p i * exp (k * X i ^ 2) * exp (-1 * (t - √k*X i)^2)
  have hf (i : I) (_ : i ∈ univ) : Integrable (f i) := by
    exact ((integrable_exp_neg_mul_sq (show (0:ℝ)<1 by norm_num)).comp_sub_right
      (√k*X i)).const_mul _
  have he (i : I) : ∫ t, f i t = p i * exp (k*X i^2) * √π := by
    unfold f
    rw [integral_const_mul,integral_sub_right_eq_self (fun t => exp (-1*t^2)),
      integral_gaussian,div_one]
  have hh (t : ℝ) : ∑ i, f i t ≤ c * exp (-(1-4*k*v) * t^2) := by
    have hi (i : I) : f i t = p i * exp (2*√k*t*X i) * exp (-t^2) := by
      unfold f
      rw [mul_assoc,mul_assoc (p i) (exp _),← exp_add,← exp_add]
      congr 2
      nlinarith [congrArg (· * X i^2) (Real.sq_sqrt hk)]
    simp only [hi,← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (h (2*√k*t)) (exp_pos _).le).trans_eq ?_
    rw [mul_assoc,← exp_add,mul_pow,mul_pow,Real.sq_sqrt hk]
    ring_nf
  have hg := (integrable_exp_neg_mul_sq (show 0 < 1 - 4*k*v by linarith)).const_mul c
  have he' := integral_mono (integrable_finsetSum univ hf) hg hh
  rw [integral_finsetSum univ hf,integral_const_mul,integral_gaussian] at he'
  simp only [he,← Finset.sum_mul] at he'
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr pi_pos)
  rw [mul_assoc c]
  exact he'.trans (mul_le_mul_of_nonneg_left (detour (by positivity) ht) hc)

end Half.Gauss
