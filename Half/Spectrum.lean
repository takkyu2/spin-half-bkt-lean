module

public import Half.Form
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Finite real spectral calculus in coordinates. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Form

open Matrix
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {A B T : Mat I ℝ}
  {x y s t r c d : ℝ} {u v w z : I → ℝ} {m n : ℕ}


structure Frame (T : Mat I ℝ) where
  V : Mat I ℝ
  eig : I → ℝ
  ortho : Vᵀ * V = 1
  powers : ∀ n, T ^ n = V * diagonal (fun i => eig i ^ n) * Vᵀ

def frame (h : T.IsSymm) : Frame T :=
  let hh : T.IsHermitian := by simpa [IsHermitian] using h.eq
  ⟨hh.eigenvectorUnitary.val,hh.eigenvalues,by
    have he := hh.eigenvectorUnitary.prop.1
    simp only [Matrix.star_eq_conjTranspose] at he
    exact he,Clock.Wave.real_power hh⟩

namespace Frame

variable (f : Frame T)
def vec (i : I) := f.V.col i

theorem iso (u : I → ℝ) : size (f.Vᵀ *ᵥ u) = size u := by
  have he := mul_eq_one_comm.mp f.ortho
  rw [size,dotProduct_mulVec,← mulVec_transpose,transpose_transpose,mulVec_mulVec,he,one_mulVec]
  rfl

theorem unit (i : I) : size (f.vec i) = 1 :=
  (congrArg (fun A : Mat I ℝ => A i i) f.ortho).trans (one_apply_eq _)

theorem ev (n : ℕ) (i : I) :
    (T ^ n) *ᵥ f.vec i = (f.eig i ^ n) • f.vec i := by
  have he := congrArg (fun M => M * f.V) (f.powers n)
  simp only [Matrix.mul_assoc,f.ortho,mul_one] at he
  funext j
  change (T^n * f.V) j i = _
  rw [he,Matrix.mul_diagonal,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem eval (n : ℕ) (i : I) : read (f.vec i) (T^n) (f.vec i) = f.eig i ^ n := by
  rw [read,f.ev,dotProduct_smul,smul_eq_mul]
  exact (congrArg (_ * ·) (f.unit i)).trans (mul_one _)

theorem tr_mul (n : ℕ) (A : Mat I ℝ) :
    (T^n * A).trace = ∑ i, f.eig i ^ n * read (f.vec i) A (f.vec i) := by
  rw [f.powers,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm f.V,Matrix.mul_assoc]
  simp only [trace,diag_apply,Matrix.diagonal_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_assoc]
  rfl

theorem tr (n : ℕ) : (T^n).trace = ∑ i, f.eig i ^ n := by
  have he := f.tr_mul n 1
  have hh (i : I) : read (f.vec i) 1 (f.vec i) = 1 := by
    rw [read,one_mulVec]; exact f.unit i
  simpa only [mul_one,hh] using he

theorem ray (n : ℕ) (u : I → ℝ) :
    read u (T^n) u = ∑ i, (f.vec i ⬝ᵥ u)^2 * f.eig i ^ n := by
  rw [f.powers,read,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
  refine sum_congr rfl fun i _ => ?_
  change (f.vec i ⬝ᵥ u) * ((diagonal _ *ᵥ _) i) = _
  rw [mulVec_diagonal]
  change _ * (_ * (f.vec i ⬝ᵥ u)) = _
  ring

theorem expand (u : I → ℝ) : ∑ i, (f.vec i ⬝ᵥ u)^2 = size u := by
  simp only [sq]
  exact f.iso u

theorem positive (h : Polar.Square T) (i : I) : 0 ≤ f.eig i := by
  have he := f.eval 1 i
  simp only [pow_one] at he
  exact (square_nn h _).trans_eq he

theorem upper (h : Bdd T c) (i : I) : f.eig i ≤ c := by
  have he := f.eval 1 i
  simp only [pow_one] at he
  rw [← he]
  simpa only [f.unit,mul_one] using h.diag (f.vec i)

end Frame

end Form
end Half
