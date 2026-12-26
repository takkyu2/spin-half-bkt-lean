module

public import Half.Project
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Mean squares of the two true components, before selecting a measurement mask. -/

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


def magnet (j : G n ↪ X) (i : State X) := Modes.mean (spins j i)

omit [Fintype X] [DecidableEq X] in
theorem magnet_abs (j : G n ↪ X) (i : State X) : |magnet j i| ≤ 1 :=
  mean_bound (fun _ => (val_abs ..).le)

def magAxis (j : G n ↪ X) (ρ : M X) := avg ρ (fun i => magnet j i ^ 2)
def mag (j : G n ↪ X) (ρ : M X) := magAxis j ρ + magAxis j (turnState ρ)
def orderSq (J : U → G n ↪ X) (ρ : M X) := ∑ u, mag (J u) ρ

def refineBy (h : n = a*m) (J : U → G n ↪ X) (z : U × G m) := sub h (J z.1) z.2

theorem mass_children (h : n = a*m) (j : G n ↪ X) (ρ : M X) :
    massSq (coarseAt h) j ρ = (a:ℝ)^2 * ∑ z : G m, magAxis (sub h j z) ρ := by
  unfold massSq magAxis
  simp only [coarse_sq,avg_mul,avg_sum]
  rfl

theorem order_refine (h : n = a*m) (J : U → G n ↪ X) (ρ : M X) :
    (a:ℝ)^2 * orderSq (refineBy h J) ρ =
      ∑ u, (massSq (coarseAt h) (J u) ρ + massSq (coarseAt h) (J u) (turnState ρ)) := by
  rw [orderSq,Fintype.sum_prod_type]
  simp only [refineBy,mag,mass_children,sum_add_distrib,Finset.mul_sum,mul_add]

theorem Pack.initial {J : U → G n ↪ X} {D d : ℝ} (hh : Pack T J K r d D)
    (hd : Available (exchange (links T)) r D ρ) (h : n = a*m) (hk : 512000*(a:ℝ)^2 ≤ K) :
    (Fintype.card (U × G m):ℝ)/125 ≤ orderSq (refineBy h J) ρ := by
  have ha := NeZero.pos a
  apply (mul_le_mul_iff_right₀ (show 0 < (a:ℝ)^2 by positivity)).mp
  rw [order_refine]
  apply le_trans _ (hh.mass hd (projects h hk))
  rw [Fintype.card_prod,Modes.card,Nat.cast_mul,Nat.cast_pow,show (n:ℝ) = a*m by exact_mod_cast h]
  exact le_of_eq (by ring)

end Polar
end Half
