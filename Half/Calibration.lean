module

public import Half.BoxScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Concrete sizes for the microscopic tests. The thermal coupling here is b divided by four. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY hiding step

namespace Polar

open Matrix NormedSpace
open scoped Matrix

variable {X Y E I : Type} [Fintype X] [DecidableEq X] [Fintype Y]
  [Fintype E] [Fintype I] [DecidableEq I] {n p : ℕ} {b r : ℝ}

variable {U : Type} [Fintype U]

open Modes

variable [NeZero n] {T : Mesh X} {j : G n ↪ X} {ρ : M X} {K : ℕ}

variable {a m l : ℕ} [NeZero a] [NeZero m] [NeZero l] [NeZero p]

variable {J : U → G n ↪ X} {D : ℝ}


set_option exponentiation.threshold 5000

def seed : ℕ := 2^28
def depth : ℕ := 332
def width : ℕ := 2^360
def cutoff : ℕ := 2^80
def strength : ℝ := 1/2^1700

instance : NeZero seed := ⟨by unfold seed; positivity⟩
instance : NeZero width := ⟨by unfold width; positivity⟩
theorem width_factor : width = seed * 2^depth := by
  unfold width seed depth
  rw [← pow_add]

theorem seed_large : (10:ℝ)^8 ≤ seed := by norm_num [seed]

theorem smoothing : 512000 * (seed:ℝ)^2 ≤ cutoff := by norm_num [seed,cutoff]

theorem width_bound (hr : 2^3500 ≤ r) : (width:ℝ)^2 ≤ r := by
  exact le_trans (by norm_num [width]) hr

theorem calibration (hr : 2^3500 ≤ r) : BoxScale width cutoff r strength := by
  have hp : 0 < r := lt_of_lt_of_le (by positivity) hr
  refine ⟨by norm_num [cutoff],by unfold width; exact even_two.pow_of_ne_zero (by decide),
    by norm_num [cutoff,width],by norm_num [width,cutoff],hp,by unfold strength; positivity,?_⟩
  have hs : 2 / (r*strength^2) ≤ 2 / (2^3500 * strength^2) := by
    have hd : 0 < strength := by unfold strength; positivity
    gcongr
  refine (add_le_add_right hs _).trans ?_
  norm_num [strength,limit,cutoff,width]

def Sized (r : ℝ) (n : ℕ) := (∃ t : ℕ, n = width*2^t) ∧
  10^8 * (n:ℝ) ≤ r ∧ r < 2 * 10^8 * (n:ℝ)

theorem sized (hr : 2^3500 ≤ r) : ∃ n, Sized r n := by
  have hw : (10:ℝ)^8 * width ≤ r := le_trans (by norm_num [width]) hr
  have hp : 0 < (width:ℝ) := by unfold width; positivity
  let f (t : ℕ) := 10^8 * (width:ℝ) * 2^t
  have he : ∃ t, r < f t := by
    obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt (r/(10^8*width)) (show (1:ℝ)<2 by norm_num)
    exact ⟨t,(div_lt_iff₀' (by positivity)).mp ht⟩
  have hk := Nat.find_spec he
  have hl (t : ℕ) (ht : t < Nat.find he) : f t ≤ r := le_of_not_gt (Nat.find_min he ht)
  cases hx : Nat.find he with
  | zero => rw [hx] at hk; simp [f] at hk; linarith
  | succ t =>
    rw [hx] at hk
    have ht := hl t (by rw [hx]; omega)
    refine ⟨width*2^t,⟨t,rfl⟩,?_,?_⟩ <;> push_cast
    · unfold f at ht; linarith
    unfold f at hk; rw [pow_succ (2:ℝ) t] at hk; linarith

end Polar
end Half
