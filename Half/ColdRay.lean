module

public import Half.EveryWidth
public import Half.ArcRay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Fixed-temperature cold ray for spin one-half, directly from the microscopic twisted boxes. No monotonicity is used. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY


open Real

variable {b : ℝ}

set_option exponentiation.threshold 8000


def slope₀ : ℝ := 1/(4*10^175)

theorem slope₀_pos : 0 < slope₀ := by unfold slope₀; positivity

theorem paid_boxes (h : 2^3502 ≤ b) : coldBoxes b slope₀ := by
  have hρ : 2^3500 ≤ b/4 := by
    rw [le_div_iff₀ (by norm_num),show (2:ℝ)^3500*4=2^3502 by norm_num]
    exact h
  obtain ⟨R,hR⟩ := Sheet.Vortex.wide_boxes hρ
  have he : slope₀*b ≤ (b/4)/10^175 := by
    unfold slope₀; linarith
  rw [show 2*(b/4)=b/2 by ring] at hR
  constructor
  · filter_upwards [eventually_ge_atTop R] with j hj
    exact he.trans (hR (2*j) (2*j) (by unfold side; omega)
      (by unfold side; exact (even_two_mul j).add (by decide)) le_rfl (by omega))
  filter_upwards [eventually_ge_atTop R] with n hn
  exact he.trans (hR (twice n) n (by rw [side_twice]; unfold side; omega)
    (by rw [side_twice]; exact even_two_mul _) (by rw [side_twice]; omega) (side_twice n).le)

theorem cold_mass (h : 2^3502 ≤ b) : μ b = 0 :=
  cold_zero (lt_of_lt_of_le (by positivity) h) slope₀_pos (paid_boxes h)

theorem cold_work (h : 2^3502 ≤ b) (i : Bool) :
    ∀ᶠ j : ℕ in atTop, slope₀/2*b ≤ stiff b (2*j) i :=
  cold_even (lt_of_lt_of_le (by positivity) h) (paid_boxes h) i

theorem slope₀_bound : 1/2^620 ≤ slope₀/2 := by norm_num [slope₀]

theorem cold_log (h : 2^3502 ≤ b) : 840 ≤ log b := by
  have hs := log_le_log (by positivity) h
  rw [log_pow] at hs
  have ht := log_le_sub_one_of_pos (show (0:ℝ) < 1/2 by norm_num)
  rw [log_div one_ne_zero (by norm_num),log_one] at ht
  norm_num at hs
  linarith only [hs,ht]

theorem cold_stiffness (h : 2^3502 ≤ b) (i : Bool) :
    slope₀/2 ≤ liminf (fun j : ℕ => stiff b (2*j) i / b) atTop ∧
    slope₀/2 < Clock.tr b / b ∧
    log b/5 ≤ liminf (fun n : ℕ => stiff b n i) atTop := by
  apply stiffness_estimates (lt_of_lt_of_le (by positivity) h) slope₀_pos _ (cold_log h) (paid_boxes h) i
  rw [slope₀,div_pow,one_pow,one_div,le_inv_mul_iff₀ (by positivity),mul_one]
  exact le_trans (by norm_num) h

end Half
