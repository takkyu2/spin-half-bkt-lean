module

public import Half.Turns
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! A second-order estimate valid even when the other vector is zero. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Phase

open Real

variable {x y t s r : ℝ}


theorem linear_sin (x : ℝ) : |x - sin x| ≤ 2*x^2 := by
  rcases le_total |x| 1 with h|h
  · have he := sin_bound h
    have ht : |x|^5 ≤ x^2 := by
      rw [← sq_abs x]
      exact pow_le_pow_of_le_one (abs_nonneg _) h (by norm_num)
    have hu : |x|^3 ≤ x^2 := by
      rw [← sq_abs x]
      exact pow_le_pow_of_le_one (abs_nonneg _) h (by norm_num)
    rw [← abs_pow] at hu
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2,
      (abs_le.mp hu).1,(abs_le.mp hu).2,sq_nonneg x]
  exact (abs_sub _ _).trans (by nlinarith [abs_sin_le_abs (x:=x),sq_abs x])

theorem cosine_loss (h : |x| ≤ π) : x^2 ≤ 8 * (1-cos x) := by
  have he : |x|/4 ≤ sin (|x|/2) := by
    refine le_trans ?_ (mul_le_sin (by positivity) (by linarith : |x|/2 ≤ π/2))
    field_simp
    nlinarith [pi_lt_four,abs_nonneg x]
  have ht := pow_le_pow_left₀ (by positivity) he 2
  rw [sin_sq_eq_half_sub, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
  have hh : cos |x| = cos x := by rcases abs_choice x with h|h <;> simp [h]
  rw [hh,div_pow,sq_abs] at ht
  linarith

theorem radial (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : |t| ≤ π)
    (he : s = (x-y)^2 + 2*x*y*(1-cos t)) :
    (x-y)^2 ≤ s ∧ x^2*t^2 ≤ 64*s := by
  have ha : 0 ≤ 1-cos t := sub_nonneg.mpr (cos_le_one _)
  have hu : (x-y)^2 ≤ s := by rw [he]; exact le_add_of_nonneg_right (by positivity)
  refine ⟨hu,?_⟩
  rcases le_total x (2*y) with h|h
  · have hm : x^2 ≤ 2*x*y := by nlinarith
    have hh := mul_le_mul hm (cosine_loss ht) (sq_nonneg t) (by positivity)
    linarith [sq_nonneg (x-y),mul_nonneg (show 0 ≤ 2*x*y by positivity) ha]
  have h₁ : t^2 ≤ 16 := by nlinarith [sq_abs t,pi_lt_four,abs_nonneg t]
  have h₂ : x^2 ≤ 4*s := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg x)]

theorem direct_error (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : |t| ≤ π)
    (he : s = (x-y)^2 + 2*x*y*(1-cos t)) :
    |x^2*t-x*y*sin t| ≤ 200*s := by
  obtain ⟨hu,hv⟩ := radial hx hy ht he
  rw [show x^2*t-x*y*sin t = x^2*(t-sin t)+x*(x-y)*sin t by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg x),abs_mul,abs_mul,abs_of_nonneg hx]
  have h₁ := mul_le_mul_of_nonneg_left (linear_sin t) (sq_nonneg x)
  have h₂ := mul_le_mul_of_nonneg_left (abs_sin_le_abs (x:=t))
    (by positivity : 0 ≤ x*|x-y|)
  have h₃ := sq_nonneg (x*|t|-|x-y|)
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at h₃
  linarith [sq_nonneg (x-y)]


end Phase

end Sheet
end Half
