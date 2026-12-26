module

public import Half.Coding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Restricting the measured window to full rows of cells. -/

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


variable {X Y : Type} [Fintype X] [Fintype Y]

def fill (e : X → Y) (f : X → Q) := Function.extend e f (fun _ => 1)

theorem complete (m : Bool) : ∑ i, detector m i = 1 := by
  rw [Fintype.sum_bool,detector_eq,detector_eq]
  simp only [Polar.sign,Bool.false_eq_true,ite_false,ite_true]
  module

omit [Fintype X] [Fintype Y] in
theorem vacant {e : X → Y} {y : Y} (f : X → Q) (h : y ∉ Set.range e) :
    fill e f y = 1 := Function.extend_apply' _ _ _ h

omit [Fintype X] [Fintype Y] in
theorem occupied {e : X → Y} (he : Function.Injective e) (f : X → Q) (x : X) :
    fill e f (e x) = f x := he.extend_apply ..

theorem resolve [DecidableEq X] {e : X → Y} (he : Function.Injective e) (m : X → Bool)
    (F : Y → Q → ℝ) (hF : ∀ y b, ∑ i, F y (detector b i) = F y 1) :
    ∑ i : X → Bool, ∏ y : Y, F y (fill e (fun x => detector (m x) (i x)) y) =
      ∏ y : Y, F y 1 := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun y => y ∈ Set.range e) (fun y => F y 1)]
  let _ : Fintype {y // y ∈ Set.range e} := Subtype.fintype (fun y => y ∈ Set.range e)
  let j : X ≃ {y // y ∈ Set.range e} := Equiv.ofInjective e he
  have hp (f : X → Q) :
      ∏ y, F y (fill e f y) = (∏ x, F (e x) (f x)) *
      ∏ y : {z // z ∉ Set.range e}, F y.val 1 := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun y => y ∈ Set.range e)]
    congr 1
    · symm
      exact Fintype.prod_equiv j _ _ fun x => by
        change _ = F (e x) (fill e f (e x))
        rw [occupied he]
    exact prod_congr rfl fun y _ => by rw [vacant f y.prop]
  simp_rw [hp]
  rw [← Finset.sum_mul,← Fintype.prod_sum (fun x i => F (e x) (detector (m x) i))]
  simp_rw [hF]
  rw [← Equiv.prod_comp j (fun y => F y.val 1)]
  rfl

def place (p : ℕ) (z : ZMod l × ZMod a) : Coord p := ↑(a*z.1.val + z.2.val)

theorem place_val (h : a*l ≤ side p) (z : ZMod l × ZMod a) :
    (place p z).val = a*z.1.val+z.2.val := by
  apply ZMod.val_natCast_of_lt
  have hw : a*z.1.val+a ≤ a*l := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ z.1.val_lt
  have := z.2.val_lt
  omega

theorem fits (h : a*l ≤ side p) :
    Function.Injective (place (l := l) (a := a) p) := by
  intro z u hu
  apply pack_inj (n := a*l) rfl
  have hh := congrArg ZMod.val hu
  rw [place_val h,place_val h] at hh
  unfold pack
  rw [hh]

abbrev Stack (a l : ℕ) [NeZero a] := ZMod l → Data a

def row (p : ℕ) (z : Stack a l) (x : ZMod a) := fill (place p)
  (fun u : ZMod l × ZMod a => input (z u.1) (x,u.2))

def letter (p k : ℕ) (r : ℝ) (z : Stack a l) :=
  (Fintype.card (ZMod l → ColorMap a) : ℝ)⁻¹ • chain (fun x => col k r (row p z x))

end Sheet
end Half
