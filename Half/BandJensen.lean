module

public import Half.Chooser
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Conditional exponential estimate and Jensen bound for two separated cut bands. -/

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


variable {r : ℕ}

theorem insurance (hc : 0 ≤ c) (hh : 0 < h) (hr : 0 < r)
    (hn : 8*h ≤ side n) (p : ℕ) :
    ∀ᶠ k in atTop, avg c n p k (fun a => Real.exp (exposure c h r a)) ≤ toll c p h ^ 2 := by
  let d := side n - 6*h
  have he : side n = 2*h+2*h+2*h+d := by unfold d; omega
  filter_upwards [uniform hc hh hr p,clear_price hc hh (show 2 ≤ 2*h by omega) (by omega) p,
    clear_price hc hh (show 2 ≤ d by omega) (by omega) p] with k h₀ h₁ h₂
  rw [avg_def,div_le_iff₀ (freeZ_pos ..),joint_law hc he]
  refine adaptive _ _ (limit_pos hc p h (2*h)).le (fun v => h₀ (List.ofFn v))
    (fun v => path_nn hc (List.ofFn v)) (mul_nonneg (sq_nonneg _) (freeZ_pos ..).le) ?_
  rw [paths_sum]
  have hp := (limit_pos hc p h (2*h)).le
  exact (mul_le_mul h₁ (mul_le_mul (mul_le_mul_of_nonneg_left h₂ hp)
    h₁ (size_nn _) (mul_nonneg hp (limit_pos hc ..).le))
    (mul_nonneg (mul_nonneg hp (size_nn _)) (size_nn _)) hp).trans (four_bounds hc he p)

theorem jensen (hc : 0 ≤ c) (hh : 0 < h) (hr : 0 < r)
    (hn : 8*h ≤ side n) (hp : h ≤ side p) :
    ∀ᶠ k in atTop, avg c n p k (exposure c h r) ≤ (4*rate c + 1) * side p / h := by
  let L := 2 * (rate c * side p / h)
  have hL : 0 ≤ L := by unfold L rate; positivity
  have he : toll c p h ^ 2 = Real.exp L := by unfold L; rw [toll,sq,← Real.exp_add,two_mul]
  filter_upwards [insurance hc hh hr hn p,
    (avg_one c n p).eventually_lt_const (by norm_num : (1:ℝ)<2)] with k hk h₁
  rw [he] at hk
  have hx := mul_le_mul_of_nonneg_left hk (Real.exp_pos (-L)).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hx
  have hi : avg c n p k (exposure c h r) ≤
      avg c n p k (fun a => Real.exp (-L) * Real.exp (exposure c h r a) + L*1) := by
    apply mono hc
    intro a
    rw [← Real.exp_add]
    linarith only [Real.add_one_le_exp (-L + exposure c h r a)]
  rw [avg_add,avg_mul,avg_mul] at hi
  have hz : (1:ℝ) ≤ side p / (h:ℝ) :=
    (one_le_div (by positivity : 0 < (h:ℝ))).mpr (by exact_mod_cast hp)
  have ht := mul_le_mul_of_nonneg_left h₁.le hL
  unfold L at hi ht hx
  simp only [div_eq_mul_inv] at hi ht hx hz ⊢
  linarith only [hi,hx,ht,hz]

def mark (y : Coord p) (z : Coord p) : ℝ := if z = y then 1 else 0

theorem single (hb : b+2*h ≤ side n) (y : Coord p) (a : Web n p k) :
    linear (picker n b h (mark y)) a = sample b h a y := by
  rw [picker_read hb]
  simp [mark,ite_mul]

theorem single_sq (hb : b+2*h ≤ side n) (y : Coord p) :
    ∑ e, picker n b h (mark y) e ^ 2 = (h:ℝ) := by
  rw [picker_cost hb]; simp [mark,ite_pow]

end Cut


end Clock
end Half
