module

public import Half.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sharp spin measurements with arbitrary choices of the two planar axes. -/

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


def selector (b : Bool) : Q := if b then hadamard else 1
def basisChange (m : X → Bool) : M X := tensor (fun x => selector (m x))

theorem ortho (m : X → Bool) : basisChange m * basisChange m = 1 := by
  rw [basisChange,tensor_mul]
  convert tensor_one using 2
  funext x
  cases hem : m x <;> simp [selector,hadamard_sq]

omit [DecidableEq X] in
theorem ortho_tr (m : X → Bool) : (basisChange m)ᵀ = basisChange m := by
  rw [basisChange,tensor_transpose]
  congr 1; funext x
  cases m x <;> simp [selector,hadamard_tr]

def mask (m : X → Bool) := into (ortho m)

theorem undo (m : X → Bool) (A : M X) : mask m (mask m A) = A := by
  rw [mask,into_def,into_def,← Matrix.mul_assoc,← Matrix.mul_assoc,ortho,
    one_mul,Matrix.mul_assoc,ortho,mul_one]

theorem mask_trace (m : X → Bool) (A : M X) : (mask m A).trace = A.trace :=
  into_trace _ _

theorem mask_exp (m : X → Bool) (A : M X) : mask m (exp A) = exp (mask m A) :=
  into_exp _ _

theorem mask_transpose (m : X → Bool) (A : M X) : (mask m A)ᵀ = mask m Aᵀ := by
  rw [mask,into_def,into_def,transpose_mul,transpose_mul,ortho_tr,Matrix.mul_assoc]

theorem mask_read (m : X → Bool) (ρ A : M X) : read (mask m ρ) A = read ρ (mask m A) := by
  conv_lhs => arg 2; rw [← undo m A]
  exact into_read _ _ _

theorem mask_s (m : X → Bool) (x : X) (b : Bool) :
    mask m (s x b) = s x (b ^^ m x) := by
  have h (x : X) : selector (m x) * selector (m x) = 1 := by
    cases m x <;> simp [selector,hadamard_sq]
  refine (into_slot (U := fun y => selector (m y)) (V := fun y => selector (m y))
    (ortho m) h x (pauli b)).trans ?_
  cases m x <;> cases b <;> simp [selector,s,hadamard_switch]

variable {K ρ : M X} {D : ℝ}

theorem Available.reframe (h : Available K r D ρ) (m : X → Bool) :
    Available (mask m K) r D (mask m ρ) := by
  have ht : basisChange m * (basisChange m)ᵀ = 1 := by rw [ortho_tr,ortho]
  have he (A : M X) : into ht A = mask m A := by rw [mask,into_def,into_def,ortho_tr]
  rw [← he,← he]
  exact turn ht h

def spinValue (x : X) (i : State X) := sign (i x)

theorem spin_d (x : X) : s x false = diagonal (spinValue x) := by
  ext i j
  by_cases hi : i = j
  · subst j; simp [s,slot_apply,pauli,spinValue]
  rw [s,slot_apply,diagonal_apply_ne _ hi]
  split
  · rename_i ha
    have hx : i x ≠ j x := fun hh => hi (funext fun y =>
      if he : y = x then by rw [he,hh] else ha _ he)
    simp [pauli,hx]
  rfl

omit [Fintype X] [DecidableEq X] in
theorem val_sq (x : X) (i : State X) : spinValue x i ^ 2 = 1 := by
  simp only [spinValue,sign]; split <;> norm_num

omit [Fintype X] [DecidableEq X] in
theorem val_abs (x : X) (i : State X) : |spinValue x i| = 1 := by
  simp only [spinValue,sign]; split <;> norm_num

theorem swap_axes (g : Net E X) : mask (fun _ : X => true) (exchange g) = exchange g := by
  simp only [exchange,base,map_sum,map_add,map_mul,mask_s]
  exact sum_congr rfl fun _ _ => add_comm ..

end Polar
end Half
