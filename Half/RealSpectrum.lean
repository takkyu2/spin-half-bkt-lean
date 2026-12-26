module

public import Half.Marginal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spectral decomposition for a real symmetric transfer and a real insertion. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

open scoped Matrix
open Cylinder

namespace Wave

variable {N l m i j u : ℕ} {q r : ℝ}


variable {I : Type} [Fintype I] [DecidableEq I] {T : Mat I ℝ}

theorem real_power (h : T.IsHermitian) (n : ℕ) :
    T ^ n = h.eigenvectorUnitary.val * diagonal (fun i => h.eigenvalues i ^ n)
      * h.eigenvectorUnitary.valᵀ := by
  conv_lhs => rw [h.spectral_theorem,← map_pow,Unitary.conjStarAlgAut_apply,diagonal_pow]
  simp [Matrix.star_eq_conjTranspose]
  rfl

theorem expansion (h : T.IsSymm) (A : Mat I ℝ) :
    ∃ (w a b : I × I → ℝ), (∀ i, 0 ≤ w i) ∧ ∀ j k,
      (A*T^j*Aᵀ*T^k).trace = ∑ z, w z * (a z ^ j * b z ^ k) := by
  have hh : T.IsHermitian := by simpa [IsHermitian] using h.eq
  let V := hh.eigenvectorUnitary.val
  let B := Vᵀ * A * V
  let d (n : ℕ) := diagonal (fun i => hh.eigenvalues i ^ n)
  refine ⟨fun z => B z.1 z.2 ^ 2,fun z => hh.eigenvalues z.2,fun z => hh.eigenvalues z.1,
    fun _ => sq_nonneg _,fun j k => ?_⟩
  have he : (A*T^j*Aᵀ*T^k).trace = (B*d j*Bᵀ*d k).trace := by
    rw [real_power hh,real_power hh]
    change (A*(V*d j*Vᵀ)*Aᵀ*(V*d k*Vᵀ)).trace = _
    unfold B
    rw [transpose_mul,transpose_mul,transpose_transpose,← Matrix.mul_assoc _ _ Vᵀ,
      trace_mul_comm _ Vᵀ]
    simp only [Matrix.mul_assoc]
  rw [he,trace,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  unfold d
  rw [diag_apply,Matrix.mul_diagonal,Matrix.mul_apply,Finset.sum_mul]
  exact sum_congr rfl fun y _ => by rw [Matrix.mul_diagonal,transpose_apply]; ring

end Wave

end Clock
end Half
