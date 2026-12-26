module

public import Half.Layout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The color-dependent correction is routed wholly inside each measured block. -/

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


def offsetField (h : Layout T P J) (M₀ : X → Bool) (c : Bool) (w : U → ℝ) (e : X × Bool) :=
  h.copy (fun u y => w u * route (off M₀ (J u) c) e.2 y) e.1

theorem offset_id (h : Layout T P J) (hm : ∀ u, Balanced M₀ (J u)) (c : Bool)
    (w : U → ℝ) (i : State X) :
    drive (links T) (offsetField h M₀ c w) i =
      ∑ u, w u * (component M₀ (J u) c i - magnet (J u) i/2) := by
  rw [drive,over_edges]
  conv_lhs => arg 2; ext b; rw [h.sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← off_id,← (h.charts u).drive_route (off_zero (hm u) c),drive_launch]
  simp only [offsetField,h.copy_here,links,Bool.false_eq_true,↓reduceIte,spins,exits,
    Finset.mul_sum,mul_assoc]

omit [DecidableEq X] in
theorem offset_price (h : Layout T P J) (c : Bool) (w : U → ℝ) :
    ∑ e, offsetField h M₀ c w e ^2 ≤ 2 * ∑ u, w u^2 := by
  rw [over_edges,Finset.mul_sum]
  conv_lhs => arg 2; ext b; rw [h.sum]
  rw [sum_comm]
  refine sum_le_sum fun u _ => ?_
  simp only [offsetField,h.copy_here,mul_pow,← Finset.mul_sum]
  rw [mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (route_price (M := 1/(n:ℝ)^2/2) (fun y => (off_size M₀ (J u) c y).le)).trans ?_
  have hn := NeZero.pos n
  exact le_of_eq (by field_simp; ring)

def liftWeights (h : Layout T P J) (m : X → Bool) (c : Bool) (w : U → ℝ) :=
  h.copy (fun u y => w u * select m (J u) c y)

theorem lift_test (h : Layout T P J) (m : X → Bool) (c : Bool) (w : U → ℝ)
    (i : State X) : test (liftWeights h m c w) i = ∑ u, w u * component m (J u) c i := by
  rw [test,h.sum]
  simp only [liftWeights,h.copy_here,component_eq,spins,Finset.mul_sum,mul_assoc]

omit [Fintype U] [Fintype X] [DecidableEq X] [NeZero n] in
theorem lift_color (h : Layout T P J) (m : X → Bool) (c : Bool) (w : U → ℝ) (x : X) :
    liftWeights h m c w x ≠ 0 → m x = c := by
  obtain ⟨⟨u,y⟩,rfl⟩ := h.cover.2 x
  intro he
  simp only [liftWeights,h.copy_here,select] at he
  split at he <;> simp_all

end Polar
end Half
