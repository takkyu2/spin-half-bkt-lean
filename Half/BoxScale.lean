module

public import Half.PatchReturn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Size conditions for a test square and its leakage bound. -/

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


structure BoxScale (n K : ℕ) (r d : ℝ) : Prop where
  pos : 1 ≤ K
  even : Even n
  small : 4*K < n
  size : (10:ℝ)^10 * K^4 ≤ n
  fine : Fine r (limit n K) d (1/10000)

variable {d : ℝ}

omit [NeZero n] in
theorem BoxScale.large (h : BoxScale n K r d) : (10000:ℝ) ≤ n := by
  have he : (1:ℝ) ≤ K := by exact_mod_cast h.pos
  linarith [one_le_pow₀ he (n := 4), h.size]

omit [Fintype X] in
theorem BoxScale.loss (h : BoxScale n K r d) (hj : Patch T j) (i : State X) :
    -leak K (spins j i) (Modes.jump (spins j i) (exits T j i)) ≤ (n:ℝ)^2 * n^2 / 5000 := by
  have hh := leakage K (spins j i) (Modes.jump (spins j i) (exits T j i))
    (show (0:ℝ) < 1/10000 by norm_num)
  rw [spins_total] at hh
  have he := mul_le_mul_of_nonneg_left (hj.jump i)
    (show 0 ≤ (K:ℝ)^4 * n^2 by positivity)
  have hm := mul_le_mul_of_nonneg_right h.size (show 0 ≤ (n:ℝ)^3 by positivity)
  linarith only [hh,he,hm,pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 4]

theorem BoxScale.gain (h : BoxScale n K r d) (hj : Patch T j) (hd : Density ρ) :
    (n:ℝ)^2 * ((n:ℝ)^2/2 + same T j (turnState ρ)/4) - kept K j ρ -
      (n:ℝ)^4/2000 ≤ gainMode K T j ρ := by
  have hl := hd.le (fun i => neg_le.mp (h.loss hj i))
  rw [hd.const] at hl
  rw [gain_id T ρ hd]
  have hc := mul_le_mul_of_nonneg_left (hj.corr hd) (sq_nonneg (n:ℝ))
  have ht := mul_le_mul_of_nonneg_left h.large (show 0 ≤ (n:ℝ)^3 by positivity)
  linarith only [hl,hc,ht,pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 4]

end Polar
end Half
