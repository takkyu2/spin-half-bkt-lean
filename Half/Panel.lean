module

public import Half.Receipt
public import Half.Sleeve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Adjoining arbitrary independent finite uniform labels at each cell. -/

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

variable {U : Type} [Fintype U] [Nonempty U] {w q j : ℕ} [NeZero w] [NeZero q] [NeZero j]


abbrev Tile (a : ℕ) [NeZero a] (U : Type) := Data a × U
abbrev Panel (a : ℕ) [NeZero a] (U : Type) (m l : ℕ) := Grid (Tile a U) m l
abbrev Strip (a : ℕ) [NeZero a] (U : Type) (l : ℕ) := ZMod l → Tile a U

def data (z : Panel a U m l) : Film a m l := fun x y => (z x y).1

def separate (a : ℕ) [NeZero a] (U : Type) (m l : ℕ) :
    Panel a U m l ≃ Film a m l × Grid U m l where
  toFun z := (data z,fun x y => (z x y).2)
  invFun z := fun x y => (z.1 x y,z.2 x y)
  left_inv _ := rfl
  right_inv _ := rfl

def lot (U : Type) [Fintype U] := (Fintype.card U:ℝ)⁻¹
theorem lot_pos (U : Type) [Fintype U] [Nonempty U] : 0 < lot U := by unfold lot; positivity

def chip (p k : ℕ) (r : ℝ) (z : Strip a U l) :=
  lot U ^ l • letter p k r (fun y => (z y).1)

def slab (p k : ℕ) (r : ℝ) (z : Panel a U m l) := chain fun x => chip p k r (z x)

def payment (r : ℝ) (h : side n = a*m) (p : ℕ) (d : Bool) (z : Panel a U m l) :=
  lot U ^ (m*l) * weight r h p d (data z)

omit [Nonempty U] in
theorem slab_eq (p k : ℕ) (r : ℝ) (z : Panel a U m l) :
    slab p k r z = lot U ^ (m*l) • ribbon p k r (data z) := by
  rw [slab]
  simp only [chip,chain_smul,prod_const,card_univ,ZMod.card,← pow_mul,mul_comm l m]
  rfl

omit [Nonempty U] in
theorem slab_limit (hr : 0 ≤ r) (h : side n = a*m) (p : ℕ) (d : Bool)
    (z : Panel a U m l) :
    Tendsto (fun k => (slab p k r z * hol p k d).trace) atTop (𝓝 (payment r h p d z)) := by
  simp only [slab_eq,Matrix.smul_mul,trace_smul,smul_eq_mul]
  exact (receipt hr h p d _).const_mul _

theorem lot_count (U : Type) [Fintype U] [Nonempty U] (m l : ℕ) [NeZero m] [NeZero l] :
    Fintype.card (Grid U m l) * lot U ^ (m*l) = 1 := by
  unfold Grid
  rw [lot,Fintype.card_fun,Fintype.card_fun,ZMod.card,ZMod.card,← pow_mul,
    mul_comm l m,Nat.cast_pow,inv_pow,mul_inv_cancel₀ (by positivity)]

theorem payment_nn (r : ℝ) (h : side n = a*m) (p : ℕ) (d : Bool) (z : Panel a U m l) :
    0 ≤ payment r h p d z :=
  mul_nonneg (pow_nonneg (lot_pos U).le _) (weight_nn ..)

theorem payment_total (hr : 0 ≤ r) (ha : Even a) (h : side n = a*m)
    (g : a*l ≤ side p) (d : Bool) (U : Type) [Fintype U] [Nonempty U] :
    ∑ z : Panel a U m l, payment r h p d z = boxZ 0 (2*r) n p (angle d) 0 := by
  let _ : Fintype (Film a m l) := inferInstance
  let _ : Fintype (Grid U m l) := inferInstance
  rw [← Equiv.sum_comp (separate a U m l).symm,Fintype.sum_prod_type,← weight_total hr ha h g d]
  refine sum_congr rfl fun v _ => ?_
  change (∑ _ : Grid U m l, lot U ^ (m*l) * weight r h p d v) = _
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,lot_count,one_mul]

end Sheet
end Half
