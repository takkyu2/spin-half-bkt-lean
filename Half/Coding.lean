module

public import Half.Transport
public import Half.DropLarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All balanced choices of axes in one cell and their finite alphabet of outcomes. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet

open Matrix NormedSpace Polar
open scoped Matrix

variable {n p k a m l : ℕ} {r : ℝ}

open Clock (Ribbon TM Web price bill hRoll vRoll)

open Modes hiding R

variable [NeZero a] [NeZero m] [NeZero l]


def splitMass (m : State (G a)) (b : Bool) (y : G a) : ℝ :=
  if m y = b then unitMass a y else 0

def EqualParts (m : State (G a)) := ∀ b, ∑ y, splitMass m b y = 1/2

abbrev ColorMap (a : ℕ) [NeZero a] := {m : State (G a) // EqualParts m}
abbrev Data (a : ℕ) [NeZero a] := ColorMap a × State (G a)

def value (z : Data a) (b : Bool) :=
  ∑ y, splitMass z.1 b y * Polar.sign (z.2 y)

def input (z : Data a) (y : G a) := detector (z.1.val y) (z.2 y)

theorem value_bound (z : Data a) (b : Bool) : |value z b| ≤ 1/2 := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← z.1.prop b]
  refine sum_le_sum fun y _ => ?_
  rw [abs_mul,show |Polar.sign (z.2 y)| = 1 by cases z.2 y <;> norm_num [Polar.sign],mul_one,
    abs_of_nonneg]
  unfold splitMass unitMass
  split <;> positivity

theorem exists_map (ha : Even a) : Nonempty (ColorMap a) := by
  have he : ∃ g : ℕ, Fintype.card (G a) = Fintype.card (Bool × Fin g) := by
    obtain ⟨u,hu⟩ := ha
    refine ⟨u*a,?_⟩
    rw [Modes.card,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,sq]
    nth_rw 1 [hu]
    ring
  obtain ⟨g,hg⟩ := he
  let f := Fintype.equivOfCardEq hg
  refine ⟨fun y => (f y).1,?_⟩
  intro b
  have hh := mass_total a
  rw [← Equiv.sum_comp f.symm,Fintype.sum_prod_type,Fintype.sum_bool] at hh ⊢
  cases b <;> simp [splitMass,unitMass] at hh ⊢ <;> linarith

omit [NeZero a] in
theorem even_size (ha : Sized r a) : Even a := by
  obtain ⟨t,e⟩ := ha.1
  rw [e]
  exact Even.mul_right (even_two.pow_of_ne_zero (by decide : 360 ≠ 0)) _

theorem invert_parts (m : ColorMap a) : EqualParts (fun y => !(m.val y)) := by
  intro b
  refine Eq.trans ?_ (m.prop (!b))
  refine sum_congr rfl fun y _ => ?_
  cases b <;> simp [splitMass]

def rotateData (a : ℕ) [NeZero a] : Equiv.Perm (Data a) where
  toFun z := (⟨fun y => !(z.1.val y),invert_parts z.1⟩, fun y => z.2 y ^^ z.1.val y)
  invFun z := (⟨fun y => !(z.1.val y),invert_parts z.1⟩, fun y => z.2 y ^^ !(z.1.val y))
  left_inv z := by simp
  right_inv z := by simp

theorem rotate_input (z : Data a) (y : G a) :
    input (rotateData a z) y = quarter (input z y) := (rotateDetector ..).symm

theorem rotate_value (z : Data a) (b : Bool) :
    value (rotateData a z) (!b) = Polar.sign b * value z b := by
  rw [value,value,Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [rotateData,Equiv.coe_fn_mk,splitMass]
  rcases Bool.eq_false_or_eq_true (z.1.val y) with h|h <;>
    cases b <;> cases z.2 y <;> simp [h,Polar.sign]

def recolor (e : Equiv.Perm (G a)) (z : Data a) : Data a :=
  (⟨z.1.val ∘ e,fun b => (Equiv.sum_comp e (splitMass z.1 b)).trans (z.1.prop b)⟩,z.2 ∘ e)

def permute (e : Equiv.Perm (G a)) : Equiv.Perm (Data a) where
  toFun := recolor e
  invFun := recolor e.symm
  left_inv z := by apply Prod.ext <;> [apply Subtype.ext; skip] <;> funext y <;> simp [recolor]
  right_inv z := by apply Prod.ext <;> [apply Subtype.ext; skip] <;> funext y <;> simp [recolor]

theorem permuted_value (e : Equiv.Perm (G a)) (z : Data a) :
    value (permute e z) = value z := by
  funext b
  exact Equiv.sum_comp e (fun y => splitMass z.1 b y * Polar.sign (z.2 y))

def reflect (a : ℕ) : Equiv.Perm (G a) where
  toFun z := (rev z.1,z.2)
  invFun z := (rev z.1,z.2)
  left_inv _ := by simp
  right_inv _ := by simp

end Sheet
end Half
