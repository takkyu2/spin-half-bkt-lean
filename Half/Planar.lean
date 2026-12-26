module

public import Half.Germ
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A real Pauli basis. Both generators have eigenvalues ±1. The clock rate is b/4. -/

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


abbrev Q := Mat Bool ℝ

def sign (i : Bool) : ℝ := if i then -1 else 1

def pauli (b : Bool) : Q := if b then
    Matrix.of (fun i j => if i = !j then 1 else 0)
  else diagonal sign

theorem pauli_symm (b : Bool) : (pauli b)ᵀ = pauli b := by
  ext i j
  cases b <;> cases i <;> cases j <;> simp [pauli]

theorem pauli_sq (b : Bool) : pauli b * pauli b = 1 := by
  ext i j
  cases b <;> cases i <;> cases j <;>
    norm_num [pauli,sign,Matrix.mul_apply,Matrix.one_apply]

def s (x : X) (b : Bool) : M X := atSlot x (pauli b)

theorem slot_transpose (x : X) (T : Q) : (atSlot x T)ᵀ = atSlot x Tᵀ := by
  change (tensor (here x T))ᵀ = tensor (here x _)
  rw [tensor_transpose]
  congr 1
  funext y
  by_cases hy : y = x <;> simp [here,hy]

theorem s_tr (x : X) (b : Bool) : (s x b)ᵀ = s x b := by rw [s,slot_transpose,pauli_symm]

theorem s_sq (x : X) (b : Bool) : s x b * s x b = 1 := by
  rw [s,← map_mul,pauli_sq,map_one]

theorem s_comm (x y : X) (b : Bool) : s x b * s y b = s y b * s x b := by
  by_cases h : x = y
  · rw [h]
  exact slot_comm h _ _

def base (x y : X) : M X := s x false * s y false + s x true * s y true
def field (x y : X) (a : ℝ) := base x y + a • (s x false - s y false) - (a^2/2) • (1:M X)

theorem base_tr (x y : X) : (base x y)ᵀ = base x y := by
  rw [base,transpose_add,transpose_mul,transpose_mul,s_tr,s_tr,s_tr,s_tr,s_comm y x,
    s_comm y x]

theorem base_swap (x y : X) : base y x = base x y := by rw [base,base,s_comm y x,s_comm y x]

theorem field_swap (x y : X) (a : ℝ) : field y x (-a) = field x y a := by
  rw [field,field,base_swap,neg_sq,neg_smul,← smul_neg,neg_sub]

def raw (g : Net E X) (v : E → ℝ) :=
  ∑ e, field (g e false) (g e true) (v e)

def exchange (g : Net E X) := ∑ e, base (g e false) (g e true)

theorem zero_field (x y : X) : field x y 0 = base x y := by simp [field]

theorem raw_zero (g : Net E X) : raw g 0 = exchange g := by
  simp [raw,zero_field,exchange]

theorem exchange_symm (g : Net E X) : (exchange g).IsSymm := by
  unfold IsSymm exchange
  rw [transpose_sum]
  simp only [base_tr]

def cost (v : E → ℝ) := (∑ e, v e^2) / 2
def linear (g : Net E X) (v : E → ℝ) :=
  ∑ e, v e • (s (g e false) false - s (g e true) false)

theorem raw_split (g : Net E X) (v : E → ℝ) :
    raw g v = exchange g + linear g v - cost v • (1:M X) := by
  simp only [raw,field,sum_sub_distrib,sum_add_distrib,exchange,linear,cost,
    ← Finset.sum_smul,Finset.sum_div]

theorem raw_symm (g : Net E X) (v : E → ℝ) : (raw g v).IsSymm := by
  unfold IsSymm raw
  simp only [field,transpose_sum,transpose_sub,transpose_add,transpose_smul,transpose_one,
    base_tr,s_tr]

end Polar
end Half
