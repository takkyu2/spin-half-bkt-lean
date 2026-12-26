module

public import Half.RealLabel
public import Half.Frame
public import Half.ArcSeam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! The real Pauli frame at a seam is conjugate to the physical ladder frame. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Polar

open Matrix NormedSpace
open scoped Matrix

variable {X Y E I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [Fintype I] [DecidableEq I] {n p : ℕ} {b r : ℝ}


open Complex

def A : Mat Bool ℂ := Matrix.of fun i j => if j then if i then -Complex.I else Complex.I else 1
def B : Mat Bool ℂ := Matrix.of fun i j => if i then if j then Complex.I/2 else -Complex.I/2 else 1/2

theorem AB : A * B = 1 := by
  ext i j
  cases i <;> cases j <;> norm_num [A,B,Matrix.mul_apply,Matrix.one_apply] <;>
    ring_nf <;> norm_num [Complex.I_sq]

def pair (i : Bool) : Mat (Digit 0) ℂ := if i then
  Complex.I • ((ladderC 0)ᵀ - ladderC 0) else ladderC 0 + (ladderC 0)ᵀ

theorem table (a : Bool) :
    renameMat Arcs.bit (pair a) = A * complexify (pauli a) * B := by
  apply rename_ext
  intro i j
  fin_cases i <;> fin_cases j <;> cases a <;>
    norm_num [pair,Arcs.bit,ladderC,plus,pauli,sign,A,B,Matrix.mul_apply,complexify_apply] <;>
    ring_nf <;> norm_num [Complex.I_sq]

def duo (x : X) (i : Bool) := atSlot x (pair i)

def bits (X : Type) : Spins 0 X ≃ State X := (Equiv.refl X).arrowCongr Arcs.bit

theorem liftAB (X : Type) [Fintype X] [DecidableEq X] :
    tensor (fun _ : X => A) * tensor (fun _ => B) = 1 := by
  rw [tensor_mul]
  simp only [AB,tensor_one]

def convertAxis (X : Type) [Fintype X] [DecidableEq X] :=
  into (I := X → Bool) (𝕜 := ℂ) (U := tensor (fun _ : X => A)) (V := tensor (fun _ => B)) (liftAB X)

theorem oriented (x : X) (i : Bool) :
    renameMat (bits X) (duo x i) = convertAxis X (complexify (s x i)) := by
  have he : complexify (s x i) = atSlot x (complexify (pauli i)) := by
    ext σ τ
    simp [s,complexify_apply,slot_apply,apply_ite Complex.ofReal]
  rw [he,convertAxis,into_slot (U := fun _ : X => A) (V := fun _ => B) (e := fun _ => AB),← table]
  apply rename_ext
  intro u v
  rw [duo,slot_apply,slot_apply]
  have h (z : X) (w : Spins 0 X) : bits X w z = Arcs.bit (w z) := rfl
  simp only [h,Equiv.apply_eq_iff_eq,rename_apply]

end Polar
end Half
