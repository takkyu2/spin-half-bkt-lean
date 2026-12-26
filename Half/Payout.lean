module

public import Half.BandJensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A cubic cutoff for a band with a square number of active cuts. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

open scoped Matrix
open Cylinder

namespace Cut

variable {l m b g d h i j : ℕ}


variable {a : ℕ}

theorem sample_fourth (hc : 0 ≤ c) (ha : 0 < a) (hb : b+2*a^2 ≤ side n) (y : Coord p) :
    ∀ᶠ k in atTop, avg c n p k (fun w => (sample b (a^2) w y) ^ 4) ≤
      96 * Real.exp c * a^4 := by
  let f := (a:ℝ)⁻¹ • picker n b (a^2) (mark y)
  have ha' : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have hf (e) : |f e| ≤ 1 := by
    rw [show f e = (a:ℝ)⁻¹ * picker n b (a^2) (mark y) e by rfl,abs_mul,abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ ha')).trans
      (picker_le (t := mark y) (by intro z; unfold mark; split <;> norm_num) _ _ _ _)
  have he : ∑ e, f e ^ 2 = 1 := by
    simp only [f,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,single_sq hb,
      Nat.cast_pow,inv_pow,inv_mul_cancel₀ (by positivity : (a:ℝ)^2 ≠ 0)]
  have ht (g : Edge n p → ℝ) (hg : ∀ e, |g e| ≤ 1) (hs : ∑ e, g e ^ 2 = 1) :
      ∀ᶠ k in atTop, avg c n p k (fun w => Real.exp (linear g w)) < 2 * Real.exp c := by
    have h := tilt_le hc hg
    rw [hs,mul_one] at h
    exact (exp_limit c g).eventually_lt_const
      (h.trans_lt (lt_mul_of_one_lt_left (Real.exp_pos _) (by norm_num)))
  filter_upwards [ht _ hf he,ht (-f) (by simpa using hf) (by simpa using he)] with k h₁ h₂
  have h : avg c n p k (fun w => linear f w ^ 4) ≤ 96 * Real.exp c := by
    linarith only [h₁,h₂,fourth_control hc f k]
  simp only [f,linear_scale,single hb,mul_pow,inv_pow,avg_mul] at h
  rwa [inv_mul_le_iff₀ (by positivity : 0 < (a:ℝ)^4),mul_comm] at h

theorem high_product {r u v : ℝ} (hr : 1 ≤ r) (hv : r < |v|) : r*(u*v) ≤ u^4 + v^4 := by
  have h : r ≤ v^2 := by nlinarith only [hr,hv,sq_abs v]
  have hu : r*u^2 ≤ v^2*u^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have hv' : r*v^2 ≤ v^2*v^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
  linarith only [hu,hv',mul_le_mul_of_nonneg_left (sq_nonneg (u-v)) (le_trans zero_le_one hr),
    sq_nonneg (u^2-v^2),sq_nonneg (u^2),sq_nonneg (v^2)]

theorem recover (hc : 0 ≤ c) (ha : 0 < a) (u v : ℝ) :
    u*v ≤ (a:ℝ)^3 * wager c (a^2) (a^3) u v + c*a +
      ((c+1) / (a:ℝ)^3) * (u^4+v^4) := by
  have ha' : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  unfold wager adjust
  push_cast
  split
  · field_simp
    linarith only [mul_nonneg hc (sq_nonneg ((a:ℝ)^2-v^2)),
      mul_nonneg hc (sq_nonneg ((a:ℝ)*v)),mul_nonneg hc (show 0 ≤ u^4 by positivity),
      show 0 ≤ u^4 by positivity,show 0 ≤ v^4 by positivity]
  rename_i h
  have hh := high_product (one_le_pow₀ ha') (u := u) (not_le.mp h)
  field_simp
  linarith only [hh,show 0 ≤ c * (a:ℝ)^4 by positivity,show 0 ≤ c * (u^4+v^4) by positivity]

end Cut


end Clock
end Half
