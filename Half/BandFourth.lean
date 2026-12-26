module

public import Half.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A fourth-moment bound for macroscopic intervals obtained at a fixed real tilt. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

variable {l b : ℕ} {r : ℝ}

theorem exp_small (hc : 0 ≤ c) {f : Edge n p → ℝ} (hf : ∀ e, |f e| ≤ 1)
    (he : c * ∑ e, f e ^ 2 ≤ 1) :
    ∀ᶠ k in atTop, avg c n p k (fun a => Real.exp (linear f a)) ≤ 2 * Real.exp 1 := by
  exact ((exp_limit c f).eventually_lt_const (((tilt_le hc hf).trans
    (Real.exp_le_exp.mpr he)).trans_lt (lt_mul_of_one_lt_left (Real.exp_pos _) (by norm_num :
      (1:ℝ) < 2)))).mono fun _ h => h.le

theorem fourth_small (hc : 0 ≤ c) {f : Edge n p → ℝ} (hf : ∀ e, |f e| ≤ 1)
    (he : c * ∑ e, f e ^ 2 ≤ 1) :
    ∀ᶠ k in atTop, avg c n p k (fun a => linear f a ^ 4) ≤ 96 * Real.exp 1 := by
  have hh := exp_small hc (f := -f) (by simpa using hf) (by simpa using he)
  filter_upwards [exp_small hc hf he,hh] with k ha hb
  linarith only [ha,hb,fourth_control hc f k]

theorem scaled_segment (hc : 0 ≤ c) (hl : b+l ≤ side n)
    (hr : 0 < r) (hw : r ≤ side p) (he : c * r^2 * l ≤ side p) :
    ∀ᶠ k in atTop, avg c n p k (fun a => band b l a ^ 4) ≤ 96 * Real.exp 1 / r^4 := by
  let f : Edge n p → ℝ := r • field p (segment b l)
  have hf (e : Edge n p) : |f e| ≤ 1 := by
    simp only [f,field,segment,Pi.smul_apply,smul_eq_mul]
    split_ifs
    · rw [← mul_div_assoc,mul_one,abs_of_pos (div_pos hr (side_pos p))]
      exact (div_le_one (side_pos p)).mpr hw
    all_goals norm_num
  have hx : c * ∑ e, f e ^ 2 ≤ 1 := by
    simp only [f,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,field_cost,segment_sq hl]
    rw [← mul_assoc,← mul_div_assoc,div_le_one (side_pos p)]
    exact he
  filter_upwards [fourth_small hc hf hx] with k h
  simp only [f,linear_scale,field_run,segment_run hl,mul_pow,avg_mul] at h
  rwa [le_div_iff₀ (pow_pos hr 4),mul_comm]

theorem sin_error (u : ℝ) : |Real.sin u - u| ≤ |u|^3 := by
  have h (v : ℝ) (hv : 0 ≤ v) : |Real.sin v - v| ≤ v^3 := by
    rcases hv.eq_or_lt with he|he
    · simp [← he]
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.sin_le hv))]
    linarith only [Real.sin_gt_sub_cube he,pow_nonneg hv 3]
  rcases le_total 0 u with hu|hu
  · rw [abs_of_nonneg hu]; exact h u hu
  rw [abs_of_nonpos hu]
  simpa only [Real.sin_neg,neg_sub_neg,abs_sub_comm u] using h (-u) (neg_nonneg.mpr hu)

def turnAngle := 2 * Real.pi

theorem turn_pos : 0 < turnAngle := by unfold turnAngle; positivity

theorem sine_linear (x y : ℝ) :
    turnAngle*(x*y) - turnAngle^3*(x^4+y^4) ≤ x * Real.sin (turnAngle*y) := by
  have ht : |x| * |y|^3 ≤ |x|^4+|y|^4 := by
    rcases le_total |x| |y| with h|h
    · have hh := mul_le_mul_of_nonneg_right h (pow_nonneg (abs_nonneg y) 3)
      linarith only [hh,pow_nonneg (abs_nonneg x) 4]
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h 3) (abs_nonneg x)
    linarith only [hh,pow_nonneg (abs_nonneg y) 4]
  have he (u : ℝ) : |u|^4 = u^4 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,pow_mul,sq_abs]
  rw [he,he] at ht
  have hh := (abs_le.mp (show |x * (Real.sin (turnAngle*y) - turnAngle*y)| ≤
      |x| * |turnAngle*y|^3 by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (sin_error _) (abs_nonneg _))).1
  rw [abs_mul,abs_of_pos turn_pos,mul_pow] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left ht (pow_pos turn_pos 3).le]

end Clock
end Half
