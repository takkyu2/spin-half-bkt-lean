module

public import Half.Carry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Coarse coefficients and averaged transport for the full magnetization. -/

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

variable {P : Mesh U} {M₀ : X → Bool}


def divg (s : Equiv.Perm U) (q : U → ℝ) (u : U) := q u - q (s.symm u)

theorem diff_sum (s : Equiv.Perm U) (q f : U → ℝ) :
    ∑ u, divg s q u * f u = ∑ u, q u * (f u - f (s u)) := by
  simp only [divg,sub_mul,mul_sub,sum_sub_distrib]
  rw [← Equiv.sum_comp s (fun u => q (s.symm u) * f u)]
  simp

theorem diff_price (s : Equiv.Perm U) (q : U → ℝ) :
    ∑ u, divg s q u ^2 ≤ 4 * ∑ u, q u^2 := by
  calc
    _ ≤ ∑ u, 2 * (q u^2 + q (s.symm u)^2) :=
      sum_le_sum fun u _ => by unfold divg; nlinarith [sq_nonneg (q u + q (s.symm u))]
    _ = _ := by
      rw [← Finset.mul_sum,sum_add_distrib,Equiv.sum_comp s.symm (fun u => q u^2)]; ring

def relay (h : Layout T P J) (b : Bool) (q : U → ℝ) :=
  march T b n (h.copy (fun u y => q u / 2 * unitMass n y))

omit [DecidableEq X] in
theorem relay_id (h : Layout T P J) (b : Bool) (q : U → ℝ) (i : State X) :
    drive (links T) (relay h b q) i = ∑ u, divg (P b) q u * (magnet (J u) i / 2) := by
  rw [relay,march_id,h.sum,diff_sum _ q (fun u => magnet (J u) i / 2)]
  refine sum_congr rfl fun u _ => ?_
  simp only [h.copy_here,h.move]
  rw [← mass_action,← mass_action,sum_div,sum_div,← sum_sub_distrib,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by unfold spins; ring

omit [DecidableEq X] in
theorem relay_price (h : Layout T P J) (b : Bool) (q : U → ℝ) :
    ∑ e, relay h b q e ^2 ≤ (∑ u, q u^2)/4 := by
  have hn := NeZero.pos n
  refine (march_cost ..).trans (le_of_eq ?_)
  rw [h.sum,Finset.mul_sum,Finset.sum_div]
  refine sum_congr rfl fun u _ => ?_
  simp only [h.copy_here,unitMass,sum_const,card_univ,Modes.card,nsmul_eq_mul,Nat.cast_pow]
  field_simp
  ring

end Polar
end Half
