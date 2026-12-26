module

public import Half.Discount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Change of the local spin axes, also for a nonuniform measurement frame. -/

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


section
variable {𝕜 : Type} [RCLike 𝕜] {U V : Mat I 𝕜}

def into (h : U*V = 1) : Mat I 𝕜 →ₐ[𝕜] Mat I 𝕜 where
  toFun A := U * A * V
  map_one' := by rw [mul_one,h]
  map_mul' A B := by
    rw [Matrix.mul_assoc (U*A),← Matrix.mul_assoc V,← Matrix.mul_assoc V,
      mul_eq_one_comm.mp h,one_mul]
    simp only [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' A B := by simp only [mul_add,add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,mul_one,Matrix.smul_mul,h]

theorem into_def (h : U*V = 1) (A : Mat I 𝕜) : into h A = U * A * V := rfl

theorem into_trace (h : U*V = 1) (A : Mat I 𝕜) :
    (into h A).trace = A.trace := by
  rw [into_def,trace_mul_cycle,mul_eq_one_comm.mp h,one_mul]

open scoped Matrix.Norms.Operator in
theorem into_exp (h : U*V = 1) (A : Mat I 𝕜) : into h (exp A) = exp (into h A) :=
  map_exp (into h) (into h).toLinearMap.continuous_of_finiteDimensional _

theorem into_read (h : U*V = 1) (A B : Mat I 𝕜) :
    (into h A * into h B).trace = (A*B).trace := by rw [← map_mul,into_trace]

theorem into_slot {U V : X → Mat I 𝕜} (h : tensor U * tensor V = 1)
    (e : ∀ x, U x * V x = 1) (x : X) (A : Mat I 𝕜) :
    into h (atSlot x A) = atSlot x (U x * A * V x) := by
  change tensor U * tensor (here x A) * tensor V = tensor (here x _)
  rw [tensor_mul,tensor_mul]
  congr 1
  funext y
  by_cases hy : y = x <;> simp [here,hy,e]

end

variable {K ρ U : Mat I ℝ} {D : ℝ}

theorem turn (h : U*Uᵀ = 1) (ha : Available K r D ρ) :
    Available (into h K) r D (into h ρ) := by
  have ht := mul_eq_one_comm.mp h
  refine ⟨orth_sand U ht ha.toDensity,?_⟩
  intro S _ _ T L he
  obtain ⟨a,b⟩ := attach he U
  have hh : (exp (r • into h K)).trace = (exp (r • K)).trace := by
    rw [← map_smul,← into_exp,into_trace]
  have hp : Play K r (fun i => T i * U) L :=
    ⟨a.trans ht,fun i => (he.2.1 i).mul (small_orth h),he.2.2.1,fun i => hh ▸ he.2.2.2 i⟩
  have hx : read (into h ρ) (into h K) = read ρ K := into_read h _ _
  rw [hx,show into h ρ = sandwich U ρ from rfl,read_sand,← b]
  exact ha.le hp

def hadamard : Q := (1 / Real.sqrt 2 : ℝ) •
    (Matrix.of fun i j : Bool => if i && j then (-1:ℝ) else 1)

theorem hadamard_tr : hadamardᵀ = hadamard := by
  ext i j; cases i <;> cases j <;> simp [hadamard]

theorem hadamard_sq : hadamard * hadamard = 1 := by
  have h : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1/2 := by
    rw [div_mul_div_comm,Real.mul_self_sqrt (by norm_num),mul_one]
  rw [hadamard,Matrix.smul_mul,Matrix.mul_smul,smul_smul,h]
  ext i j
  cases i <;> cases j <;> norm_num [Matrix.mul_apply,Matrix.one_apply]

theorem hadamard_switch (i : Bool) : hadamard * pauli i * hadamard = pauli (!i) := by
  have h : hadamard * pauli i = pauli (!i) * hadamard := by
    ext a b
    cases i <;> cases a <;> cases b <;> simp [hadamard,pauli,sign,Matrix.mul_apply]
  rw [h,Matrix.mul_assoc,hadamard_sq,mul_one]

end Polar
end Half
