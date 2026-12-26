module

public import Half.Cost
public import Half.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! A diamagnetic bound on the curvature and an explicit hot interval. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

variable {b : ℝ}

theorem gauss (hb : 0 ≤ b) (n : ℕ) (i : Bool) (t : ℝ) :
    Real.exp (-(b/4)*t^2) ≤ twist b n i t / Z 0 n (1/2) b := by
  have h := box_cost (show 0 ≤ b * (1/2) by positivity) n n t
  rw [mul_div_cancel_right₀ _ (side_pos _).ne',show b*(1/2)/2 = b/4 by ring] at h
  rw [twist,square_box,square_free]
  exact h

theorem kinetic (hb : 0 ≤ b) (n : ℕ) (i : Bool) : stiff b n i ≤ b/2 := by
  have hc : Curvature (fun t : ℝ => b/4*t^2) (b/2) := by
    refine ⟨by simp,fun t => b/2*t,by simp,?_,by simpa using (hasDerivAt_id' (0:ℝ)).const_mul (b/2)⟩
    intro t
    convert ((hasDerivAt_id' t).pow 2).const_mul (b/4) using 1
    norm_num
    ring
  refine (curvature_U (show 0 ≤ b * (1/2) by positivity) 0 n i).compare hc ?_
  intro t
  unfold angleLoss
  have h := gauss hb n i t
  unfold twist at h
  linarith only [h,Real.add_one_le_exp (-(b/4)*t^2)]

theorem even_test (hb : 0 < b) (h : μ b = 0) (k : ℕ) (i : Bool) :
    897/5000 < drop b (2*k) i ∧ drop b (2*k) i ≤ stiff b (2*k) i :=
  ⟨strict_even (by norm_num) hb h k i,D_le_U (by norm_num) hb.le ..⟩

theorem all_test (hb : 0 < b) (h : μ b = 0) (n : ℕ) (i : Bool) :
    91/1000 < stiff b n i := strict_all (by norm_num) hb h n i

theorem hot_ne (hb : 0 < b) (h : b ≤ 897/2500) : μ b ≠ 0 := by
  intro hz
  obtain ⟨hl,hm⟩ := even_test hb hz 0 false
  linarith only [hl,hm,kinetic hb.le (2*0) false,h]

end Half
