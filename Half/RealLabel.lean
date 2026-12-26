module

public import Half.OpenLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Identifying the physical spin-half doublet with the two-leg basis. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Arcs

open Matrix

variable {Ω Λ X : Type} [Fintype X] [DecidableEq X]


open scoped Kronecker

def bit : Digit 0 ≃ Bool where
  toFun i := decide (i = 1)
  invFun b := if b then 1 else 0
  left_inv i := by fin_cases i <;> decide
  right_inv b := by cases b <;> decide

def colors := Equiv.prodCongr bit bit

set_option maxHeartbeats 700000 in
theorem rename_spin (a b : Bool) :
    renameMat colors (physical 0 (a,branch b)) = fundamental (a,branch b) := by
  apply rename_ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> cases a <;> cases b <;>
    norm_num [colors,bit,physical,replicated,fundamental,replica_zero,replica_one,
      spinOp,ladderC,plus,atom,branch,Matrix.kronecker_apply,Matrix.one_apply]

def change (T : PairMat 0) := mixU * (renameMat colors T) * mixV

theorem change_trace (T : PairMat 0) : (change T).trace = T.trace := by
  rw [change,Matrix.trace_mul_comm,← Matrix.mul_assoc,mul_eq_one_comm.mp mix_inv,one_mul,
    rename_trace]

theorem change_mul (S T : PairMat 0) : change (S*T) = change S * change T := by
  rw [change,change,change,map_mul,Matrix.mul_assoc (mixU * renameMat colors S) mixV,
    ← Matrix.mul_assoc mixV,← Matrix.mul_assoc mixV,mul_eq_one_comm.mp mix_inv,one_mul]
  simp only [Matrix.mul_assoc]

def vertexOp (b : Bool) (v : Vec) :=
  v false • mixed (physical 0) (false,b) + v true • mixed (physical 0) (true,b)

theorem change_atom (i b : Bool) :
    change (mixed (physical 0) (i,b)) = switch b (basis i) := by
  have h : renameMat colors (mixed (physical 0) (i,b)) = mixed fundamental (i,b) := by
    cases i <;> simp only [mixed,ite_true,Bool.false_eq_true,ite_false,map_add,map_smul,map_sub,rename_spin]
  rw [change,h,mixed_table,Matrix.mul_assoc,mix_inv,mul_one,switch_basis]

theorem change_vertex (b : Bool) (v : Vec) : change (vertexOp b v) = switch b v := by
  rw [vertexOp,show ∀ (x y : ℂ) (A B : PairMat 0),
    change (x • A + y • B) = x • change A + y • change B from fun _ _ _ _ => by
      simp only [change,map_add,map_smul,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul],change_atom,change_atom]
  apply color_ext
  intro i j k l
  cases i <;> cases k <;> simp [switch,vecMulVec_apply,aVec,basis] <;>
    split_ifs <;> ring

end Arcs
end Half
