module

public import Half.Flux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Linear functionals for finite clocks, normalized by the physical partition function. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

def avg (c : ℝ) (n p k : ℕ) : (Web n p k → ℝ) →ₗ[ℝ] ℝ where
  toFun F := total c n p k F / freeZ 0 c n p
  map_add' F G := by simp [total,mul_add,sum_add_distrib,add_div]
  map_smul' r F := by simp [total,← mul_div_assoc,Finset.mul_sum,mul_left_comm r]

theorem avg_def (F : Web n p k → ℝ) : avg c n p k F = total c n p k F / freeZ 0 c n p := rfl

variable {F G : Web n p k → ℝ}

theorem mono_support (hc : 0 ≤ c) (h : ∀ a, weight c a ≠ 0 → F a ≤ G a) :
    avg c n p k F ≤ avg c n p k G := by
  apply div_le_div_of_nonneg_right _ (freeZ_pos ..).le
  refine sum_le_sum fun a _ => ?_
  rcases (weight_nn hc a).eq_or_lt with ha|ha
  · rw [← ha,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h a ha.ne') ha.le

theorem mono (hc : 0 ≤ c) (h : ∀ a, F a ≤ G a) :
    avg c n p k F ≤ avg c n p k G := mono_support hc fun a _ => h a

theorem nn (hc : 0 ≤ c) (h : ∀ a, 0 ≤ F a) : 0 ≤ avg c n p k F :=
  (map_zero (avg c n p k)).symm.le.trans (mono hc h)

theorem avg_add (F G : Web n p k → ℝ) :
    avg c n p k (fun a => F a + G a) = avg c n p k F + avg c n p k G := map_add ..

theorem avg_sub (F G : Web n p k → ℝ) :
    avg c n p k (fun a => F a - G a) = avg c n p k F - avg c n p k G := map_sub ..

theorem avg_mul (b : ℝ) (F : Web n p k → ℝ) :
    avg c n p k (fun a => b * F a) = b * avg c n p k F := map_smul (avg c n p k) b F

theorem avg_one (c : ℝ) (n p : ℕ) :
    Tendsto (fun k => avg c n p k (fun _ => 1)) atTop (𝓝 1) := by
  simpa only [avg_def,total,mul_one,div_self (freeZ_pos ..).ne'] using
    (empty c n p).div_const (freeZ 0 c n p)

theorem exp_limit (c : ℝ) (f : Edge n p → ℝ) :
    Tendsto (fun k => avg c n p k fun a => Real.exp (linear f a)) atTop
      (𝓝 (netZ 0 c (gridNet n p) (tilted f) / freeZ 0 c n p)) :=
  (mgf c f).div_const _

theorem fourth (x : ℝ) : x^4 ≤ 24 * (Real.exp x + Real.exp (-x)) := by
  have h := Real.pow_div_factorial_le_exp |x| (abs_nonneg _) 4
  norm_num [Nat.factorial,show |x|^4 = x^4 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,pow_mul,sq_abs]] at h
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at h
    linarith only [h,Real.exp_pos (-x)]
  rw [abs_of_nonpos hx] at h
  linarith only [h,Real.exp_pos x]

theorem linear_neg (f : Edge n p → ℝ) (a : Web n p k) : linear (-f) a = -linear f a := by
  simp [linear]

theorem linear_scale (t : ℝ) (f : Edge n p → ℝ) (a : Web n p k) :
    linear (t • f) a = t * linear f a := by simp [linear,Finset.mul_sum,mul_assoc]

theorem fourth_control (hc : 0 ≤ c) (f : Edge n p → ℝ) (k : ℕ) :
    avg c n p k (fun a => linear f a ^ 4) ≤
    24 * (avg c n p k (fun a => Real.exp (linear f a)) +
      avg c n p k (fun a => Real.exp (linear (-f) a))) := by
  rw [← avg_add,← avg_mul]
  exact mono hc fun a => by rw [linear_neg]; exact fourth _

end Clock
end Half
