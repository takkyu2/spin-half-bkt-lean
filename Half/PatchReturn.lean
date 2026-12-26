module

public import Half.PatchTests
public import Half.PatchEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summing the quadratic field price and the gain of the test over all modes. -/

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


theorem cost_mode (K : ℕ) (j : G n ↪ X) (k : G n) :
    ∑ t, cost (fieldMode K j k t) = (n:ℝ)^2 * (2 * (1-γ k) * V K (γ k)) := by
  simp only [fieldMode,cost_launch,outgoing,mul_pow,B_sq _ (abs_gamma k),
    ← Finset.mul_sum,← Finset.sum_div,gradient_price]
  ring

theorem total_cost (h : Even n) (K : ℕ) (j : G n ↪ X) :
    ∑ k, ∑ t, cost (fieldMode K j k t) = (n:ℝ)^2 * ((I₀ n K + I₂ n K) / 4) := by
  simp only [cost_mode,← Finset.mul_sum,sum_V h]

theorem return_mode (T : Mesh X) (ρ : M X) (K : ℕ) (j : G n ↪ X) (k : G n) (t : Bool) :
    pairing (links T) ρ (probeMode K j k t) (fieldMode K j k t) =
      avg ρ (fun i => mixed K k t (spins j i) (exits T j i)) := by
  rw [pairing]
  congr 1
  funext i
  have he : test (probeMode K j k t) i = A K (γ k) * coef k t (spins j i) := by
    change test (times (A K (γ k)) (standing j k) t) i = _
    rw [times_test,standing,test_put,coef]
  rw [he,Modes.mixed,fieldMode,drive_launch]
  simp only [trial,outgoing,Finset.mul_sum,mul_assoc]

def kept (K : ℕ) (j : G n ↪ X) (ρ : M X) := avg ρ (fun i => low K (spins j i))

def gainMode (K : ℕ) (T : Mesh X) (j : G n ↪ X) (ρ : M X) :=
  ∑ k, ∑ t, pairing (links T) ρ (probeMode K j k t) (fieldMode K j k t)

omit [Fintype X] [DecidableEq X] in
theorem spins_total (j : G n ↪ X) (i : State X) :
    ∑ y, spins j i y ^2 = (n:ℝ)^2 := by
  simp only [spins,val_sq,sum_const,card_univ,Modes.card,nsmul_eq_mul,Nat.cast_pow,mul_one]

theorem gain_id (T : Mesh X) (ρ : M X) (hd : Density ρ) (K : ℕ) (j : G n ↪ X) :
    gainMode K T j ρ = (n:ℝ)^2 * ((n:ℝ)^2/2 + avg ρ (virtual j)/4) - kept K j ρ +
      avg ρ (fun i => leak K (spins j i) (Modes.jump (spins j i) (exits T j i))) := by
  unfold gainMode
  simp only [return_mode,← avg_sum,mixed_sum,spins_total]
  unfold kept virtual
  simp only [avg_add,avg_sub,avg_mul,div_eq_inv_mul,hd.const]

end Polar
end Half
