module

public import Half.Spool
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spin rotation by a quarter turn at a measured vertex. -/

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


def localR := hadamard * pauli false

theorem local_orth : localR * localRᵀ = 1 := by
  rw [localR,transpose_mul,hadamard_tr,pauli_symm,Matrix.mul_assoc,← Matrix.mul_assoc
    (pauli false),pauli_sq,one_mul,hadamard_sq]

def quarter := into (U := localR) (V := localRᵀ) local_orth

theorem rotateAxis (a : Bool) : quarter (pauli a) = Polar.sign a • pauli (!a) := by
  have hx : pauli false * pauli a * pauli false = Polar.sign a • pauli a := by
    ext i j
    cases a <;> cases i <;> cases j <;> norm_num [Matrix.mul_apply,pauli,Polar.sign]
  rw [quarter,into_def,localR,transpose_mul,pauli_symm,hadamard_tr,
    ← Matrix.mul_assoc,Matrix.mul_assoc hadamard _ (pauli a),Matrix.mul_assoc hadamard _
    (pauli false),hx,Matrix.mul_smul,Matrix.smul_mul,hadamard_switch]

theorem detector_eq (m i : Bool) :
    detector m i = (1/2:ℝ) • (1 + Polar.sign i • pauli m) := by
  have he : point i = (1/2:ℝ) • (1 + Polar.sign i • pauli false) := by
    ext j k
    cases i <;> cases j <;> cases k <;> norm_num [point,Matrix.one_apply,pauli,Polar.sign]
  cases m
  · simpa only [detector,selector,Bool.false_eq_true,ite_false,one_mul,mul_one] using he
  rw [detector,selector,ite_eq_left rfl,he,Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul,
    mul_one,hadamard_sq,Matrix.mul_smul,Matrix.smul_mul,hadamard_switch]
  rfl

theorem rotateDetector (m i : Bool) :
    quarter (detector m i) = detector (!m) (i ^^ m) := by
  rw [detector_eq,detector_eq,map_smul,map_add,map_one,map_smul,rotateAxis,smul_smul]
  cases m <;> cases i <;> simp [Polar.sign]

def cost : Color → ℝ
  | none => 1
  | some b => Polar.sign b

theorem rotateGate (w e s t : Color) :
    quarter (gate w e s t) = (cost w * cost e * cost s * cost t) •
      gate (change true w) (change true e) (change true s) (change true t) := by
  cases w <;> cases e <;> cases s <;> cases t <;>
    simp [gate,change,cost,rotateAxis,axis]

theorem rotateFactor (w e s t : Cable k) (A : Q) :
    factor w e s t A = (charge true w * charge true e * charge true s * charge true t) *
      factor (rotate true w) (rotate true e) (rotate true s) (rotate true t) (quarter A) := by
  let f (i : Fin k) := cost (w i) * cost (e i) * cost (s i) * cost (t i)
  let g (i : Fin k) := gate (rotate true w i) (rotate true e i) (rotate true s i)
    (rotate true t i)
  have he (a : Cable k) : (∏ i, cost (a i)) = charge true a := by
    refine prod_congr rfl fun i _ => ?_
    cases a i <;> rfl
  have hp : (List.ofFn fun i => f i • g i).prod = (∏ i, f i) • (List.ofFn g).prod := by
    simpa only [List.map_ofFn,Function.comp_def,List.prod_ofFn,id_eq] using!
      list_weight g f (List.ofFn (id : Fin k → Fin k))
  unfold factor
  rw [← into_trace local_orth,map_mul,map_list_prod,List.map_ofFn]
  change ((List.ofFn fun i => quarter (gate (w i) (e i) (s i) (t i))).prod * quarter A).trace = _
  simp only [rotateGate]
  change ((List.ofFn fun i => f i • g i).prod * quarter A).trace = _
  rw [hp,Matrix.smul_mul,trace_smul,smul_eq_mul]
  simp only [f,prod_mul_distrib,he]
  rfl

end Sheet
end Half
