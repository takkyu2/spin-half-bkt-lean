module

public import Half.Signal
public import Half.Ribbon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Symmetric real columns and orthogonal seam insertion. -/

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


def R (p k : ℕ) (d : Bool) : Equiv.Perm (Ribbon p k) where
  toFun v y := rotate d (v y)
  invFun v y := rotate d (v y)
  left_inv v := by
    funext y i
    change change d (change d (v y i)) = _
    cases d <;> cases v y i <;> simp [change,axis]
  right_inv v := by
    funext y i
    change change d (change d (v y i)) = _
    cases d <;> cases v y i <;> simp [change,axis]

def fee (d : Bool) (v : Ribbon p k) := ∏ y, charge d (v y)

theorem fee_sq (d : Bool) (v : Ribbon p k) : fee d v * fee d v = 1 := by
  simp only [fee,charge,← prod_mul_distrib]
  refine prod_eq_one fun y _ => prod_eq_one fun i _ => ?_
  cases v y i with
  | none => exact one_mul _
  | some b => cases b <;> cases d <;> simp [Polar.phase,Polar.sign]

@[simp] theorem R_false (v : Ribbon p k) : R p k false v = v := by
  funext y i
  change change false (v y i) = _
  cases v y i <;> rfl

@[simp] theorem fee_false (v : Ribbon p k) : fee false v = 1 := by
  refine prod_eq_one fun y _ => prod_eq_one fun i _ => ?_
  cases v y i <;> rfl

theorem R_bill (r : ℝ) (d : Bool) (v : Ribbon p k) : bill r (R p k d v) = bill r v := by
  refine prod_congr rfl fun y _ => prod_congr rfl fun i _ => ?_
  change Clock.cost r k (change d (v y i)) = _
  cases v y i <;> rfl

def hol (p k : ℕ) (d : Bool) : TM p k :=
  Matrix.of fun u v => if R p k d v = u then fee d v else 0

theorem hol_col (d : Bool) (T : TM p k) (u v : Ribbon p k) :
    (T * hol p k d) u v = T u (R p k d v) * fee d v := by
  simp [Matrix.mul_apply,hol]

theorem hol_orth (p k : ℕ) (d : Bool) : (hol p k d)ᵀ * hol p k d = 1 := by
  ext u v
  rw [hol_col,transpose_apply,hol,Matrix.of_apply,Matrix.one_apply]
  by_cases h : u = v <;> simp [h,fee_sq]

@[simp] theorem hol_zero (p k : ℕ) : hol p k false = 1 := by
  ext u v
  simp [hol,Matrix.one_apply,eq_comm]

def unit (r : ℝ) (A : Coord p → Q) (u v w : Ribbon p k) :=
  Real.sqrt (bill r u) * Real.sqrt (bill r v) * bill r w *
    ∏ y, factor (u y) (v y) (w (y-1)) (w y) (A y)

def col (k : ℕ) (r : ℝ) (A : Coord p → Q) : TM p k :=
  Matrix.of fun u v => ∑ w, unit r A u v w

theorem col_tr (k : ℕ) (r : ℝ) (A : Coord p → Q) :
    (col k r A)ᵀ = col k r A := by
  ext u v
  refine sum_congr rfl fun w _ => ?_
  rw [unit,unit,mul_comm (Real.sqrt (bill r v))]
  unfold factor
  simp_rw [gate_flip (v _ _)]

end Sheet
end Half
