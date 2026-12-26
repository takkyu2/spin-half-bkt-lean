module

public import Half.Complete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Block measurements on a cylinder with an optional unmeasured interval of rows. -/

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


abbrev Grid (S : Type) (m l : ℕ) := ZMod m → ZMod l → S
abbrev Film (a m l : ℕ) [NeZero a] := Grid (Data a) m l

def wall (h : side n = a*m) (p : ℕ) (z : Film a m l) (u : Rect n p) :=
  let v := (digits h).symm u.1
  row p (z v.1) v.2 u.2

theorem wall_cell (h : side n = a*m) (g : side p = a*l) (z : Film a m l)
    (u : Modes.R m l) (v : G a) :
    wall h p z (cell h g u v) = input (z u.1 u.2) v := by
  rw [wall,cell_def]
  simp only [Equiv.symm_apply_apply,row]
  exact occupied (fits g.ge) _ (u.2,v.2)

theorem input_sq (z : Data a) (y : G a) : input z y * (input z y)ᵀ = input z y := by
  have hs (m : Bool) : (selector m)ᵀ = selector m := by cases m <;> simp [selector,hadamard_tr]
  have ht (m : Bool) : selector m * selector m = 1 := by cases m <;> simp [selector,hadamard_sq]
  have hp (i : Bool) : point i * point i = point i := by simp [point,diagonal_mul_diagonal]
  simp only [input,detector,transpose_mul,hs,show ∀ i : Bool, (point i)ᵀ = point i from
    fun _ => diagonal_transpose _]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (selector _) (selector _),ht,one_mul,
    ← Matrix.mul_assoc (point _) (point _),hp]

omit [NeZero l] in
theorem wall_sq (h : side n = a*m) (p : ℕ) (z : Film a m l) :
    tensor (wall h p z) * (tensor (wall h p z))ᵀ = tensor (wall h p z) := by
  rw [tensor_transpose,tensor_mul]
  congr 1
  funext x
  simp only [wall,row,fill]
  rw [Function.extend]
  split <;> simp [input_sq]

omit [NeZero l] in
theorem wall_nn (r : ℝ) (h : side n = a*m) (p : ℕ) (z : Film a m l) (d : Bool) :
    0 ≤ physical r d (wall h p z) := by
  have he := (Square.thermal ((seam_symm n p d).smul r)).sand (tensor (wall h p z))ᵀ
  unfold physical
  rw [← wall_sq h p z,← Matrix.mul_assoc,trace_mul_comm _ (_ᵀ)]
  unfold Polar.sandwich at he
  rw [transpose_transpose] at he
  rw [← Matrix.mul_assoc]
  exact sum_nonneg fun i _ => he.nn i

def batch (a l : ℕ) [NeZero a] [NeZero l] := (Fintype.card (ZMod l → ColorMap a) : ℝ)⁻¹
def weight (r : ℝ) (h : side n = a*m) (p : ℕ) (d : Bool) (z : Film a m l) :=
  batch a l ^ m * physical r d (wall h p z)

theorem weight_nn (r : ℝ) (h : side n = a*m) (p : ℕ) (d : Bool) (z : Film a m l) :
    0 ≤ weight r h p d z :=
  mul_nonneg (by unfold batch; positivity) (wall_nn ..)

end Sheet
end Half
