module

public import Half.Measured
public import Half.MeanLinear
public import Half.Witness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Aligned blocks. Each step of the translation uses a disjoint tiling. -/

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

namespace Box

local notation "Sites" => Modes.R

variable [NeZero n] [NeZero p] {Ω : Type} [Fintype Ω] {P : Mass Ω}
  (h : m = q*n) (k' : l = q*p) {C V : ℝ}


def total (f : Sites m l → ℝ) (x : Sites n p) := ∑ y, f (cell h k' x y)

def mean (f : Sites m l → ℝ) (x : Sites n p) := (q:ℝ)⁻¹ ^ 2 * total h k' f x

def diff (b : Bool) (f : Sites m l → ℝ) (x : Sites m l) := f x - f (x+dir b)

theorem total_sum (f : Sites m l → ℝ) : ∑ x, total h k' f x = ∑ x, f x :=
  (tiling_sum h k' f).symm

theorem count (n p : ℕ) [NeZero n] [NeZero p] :
    Fintype.card (Sites n p) = n*p := by rw [Fintype.card_prod,ZMod.card,ZMod.card]

theorem walk (b : Bool) (x : Sites n p) (y : G q) :
    cell h k' (x+dir b) y = cell h k' x y + q • dir b := by
  cases b <;> simp [dir,cell_def,Prod.add_def,Prod.smul_mk,Polar.digit_add]

omit [NeZero m] [NeZero l] in
theorem telescope (b : Bool) (f : Sites m l → ℝ) (x : Sites m l) (s : ℕ) :
    ∑ i ∈ range s, diff b f (x+i • dir b) = f x - f (x+s • dir b) := by
  induction s with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ,ih,diff,succ_nsmul,← add_assoc]
    ring

def stepCost (b : Bool) (F : Ω → Sites m l → ℝ) (i : Fin q) (x : Sites n p) (z : Ω) :=
  ∑ y, (q:ℝ)⁻¹ * diff b (F z) (cell h k' x y + i.val • dir b)

omit [Fintype Ω] in
theorem steps (b : Bool) (F : Ω → Sites m l → ℝ) (x : Sites n p) (z : Ω) :
    ∑ i, stepCost h k' b F i x z = Fintype.card (Fin q) * diff b (mean h k' (F z)) x := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  simp only [stepCost,← Finset.mul_sum]
  rw [sum_comm,Fintype.card_fin,diff,mean,mean,← mul_sub,total,total,← sum_sub_distrib]
  simp only [walk]
  field_simp
  refine sum_congr rfl fun y _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => diff b (F z) (cell h k' x y + i • dir b)) q,
    telescope]

theorem mean_linear (b : Bool) (F : Ω → Sites m l → ℝ)
    (hl : P.Linear (fun x z => diff b (F z) x) C (fun _ => V)) :
    P.Linear (fun x z => diff b (mean h k' (F z)) x) C (fun _ => V) := by
  apply Mass.Linear.average (stepCost h k' b F) _ (steps h k' b F)
  intro i
  let e := (tiled h k').trans (Equiv.addRight (i.val • dir b))
  have ht := hl.array e (fun _ => (q:ℝ)⁻¹)
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  apply ht.relax
  intro x
  rw [sum_const,card_univ,show Fintype.card (G q) = q*q from count q q,
    nsmul_eq_mul,Nat.cast_mul]
  exact le_of_eq (by field_simp)

end Box

end Sheet
end Half
