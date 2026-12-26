module

public import Half.RowBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Commutation of the two cuts on local measurements and auxiliary marks. -/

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

set_option synthInstance.maxSize 512

variable {U : Type} [Fintype U] [Nonempty U] {w q j : ℕ} [NeZero w] [NeZero q] [NeZero j]

open Form Cylinder

variable (hr : Ready r a) (g : a*l ≤ side p) {c d t : ℝ}


section
omit [Nonempty U] [Fintype U]

def part (h : m = w*(2*j)) (σ : Equiv.Perm U) (i : ZMod (2*j))
    (z : Panel a U m l) : Panel a U w l :=
  if lowDigit (show 2*j=2*j from rfl) i = 0 then readSegments _ h z i else
    (mirror σ).symm (readSegments _ h z i)

omit [NeZero l] in
theorem roll_eq (h : m = w*(2*j)) (σ : Equiv.Perm U) (f : Panel a U w l → ℝ) (z : Panel a U m l) :
    roll h σ f z = ∑ i, f (part h σ i z) := by
  unfold roll
  exact sum_congr rfl fun i _ => by unfold alt part; split <;> rfl

variable {s : ℕ} [NeZero s]

theorem part_rows (h : m = w*(2*j)) (e : l = q*s)
    (σ : Equiv.Perm U) (i : ZMod (2*j)) (u : ZMod s) (z : Panel a U m l) :
    part h σ i (rowsAt e u z) = rowsAt e u (part h σ i z) := by
  unfold part
  split <;> rfl

omit [NeZero l] in
theorem part_up (h : m = w*(2*j)) (σ τ : Equiv.Perm U)
    (he : Function.Commute σ.symm τ.symm)
    (i : ZMod (2*j)) (z : Panel a U m l) :
    part h σ i (up τ z) = up τ (part h σ i z) := by
  unfold part
  split
  · rfl
  funext x y
  exact Prod.ext rfl (he _)

theorem roll_stack (h : m = w*(2*j)) (e : l = q*s) (σ : Equiv.Perm U)
    (f : ZMod s → Panel a U w q → ℝ) :
    roll h σ (stack e f) = stack e (fun u => roll h σ (f u)) := by
  funext z
  simp only [roll_eq,stack,part_rows]
  rw [Finset.sum_comm]

theorem roll_twin (h : m = w*(2*j)) (σ τ : Equiv.Perm U) (he : Function.Commute σ.symm τ.symm)
    (f : Panel a U w l → ℝ) :
    roll h σ (twin τ f) = twin τ (roll h σ f) := by
  funext z
  simp only [roll_eq,twin,part_rows,part_up _ _ _ he,sum_add_distrib]

omit [NeZero l] in
theorem roll_slide (h : m = w*(2*j)) (σ : Equiv.Perm U) (f : Panel a U w l → ℝ) (u : ZMod l) :
    roll h σ (f ∘ slideY u) = roll h σ f ∘ slideY u := by
  funext z
  simp only [roll_eq,Function.comp_apply]
  exact sum_congr rfl fun i _ => by unfold part; split <;> rfl

end

end Sheet
end Half
