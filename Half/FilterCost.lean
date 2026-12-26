module

public import Half.Flat
public import QXY.Gauge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! A diagonal tilt. Its energetic price uses only the squared change across a move. -/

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


variable {A K : Mat I ℝ} {f : I → ℝ} {a : ℝ}

def screen (f : I → ℝ) := diagonal fun i => Real.exp (f i)

def correction (f : I → ℝ) (K : Mat I ℝ) :=
  Matrix.of fun i j => (Real.cosh (f i - f j) - 1) * K i j

theorem corr_id (f : I → ℝ) (K : Mat I ℝ) :
    (2:ℝ) • (screen f * correction f K * screen f) =
      screen f * screen f * K + K * (screen f * screen f) -
        (2:ℝ) • (screen f * K * screen f) := by
  ext i j
  simp only [screen,correction,diagonal_mul_diagonal,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.of_apply,
    Real.cosh_eq,neg_sub,Real.exp_sub]
  have hi := Real.exp_pos (f i)
  have hj := Real.exp_pos (f j)
  field_simp

theorem read_reverse (h : A.IsSymm) (k : K.IsSymm) (f : I → ℝ) :
    read A (K*(screen f*screen f)) = read A (screen f*screen f*K) := by
  rw [read,read,← Matrix.trace_transpose (A * _),transpose_mul,transpose_mul,transpose_mul,
    h.eq,k.eq,screen,diagonal_transpose,trace_mul_comm]

theorem corr_tr (h : A.IsSymm) (k : K.IsSymm) (f : I → ℝ) :
    read A ((screen f)ᵀ * screen f * K) - read (sandwich (screen f) A) K =
    read (sandwich (screen f) A) (correction f K) := by
  have ht := congrArg (read A) (corr_id f K)
  have he := read_reverse h k f
  rw [read_sand,read_sand,show (screen f)ᵀ = screen f by simp [screen]]
  simp only [read,Matrix.mul_smul,trace_smul,smul_eq_mul,mul_sub,mul_add,trace_add,trace_sub]
    at ht he ⊢
  linarith

omit [DecidableEq I] in
theorem corr_bound (h : Flat K) (k : Square A) (ha : a ≤ 1)
    (hf : ∀ i j, K i j ≠ 0 → |f i - f j| ≤ a) :
    read A (correction f K) ≤ a^2 * A.trace := by
  apply (le_abs_self _).trans
  apply h.bound k (sq_nonneg _)
  intro i j
  rw [correction,Matrix.of_apply,abs_mul]
  by_cases he : K i j = 0
  · simp [he]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hg := hf i j he
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh _))]
  refine (cosh_loss (hg.trans ha)).trans ?_
  simpa using pow_le_pow_left₀ (abs_nonneg _) hg 2

theorem penalty_bound (h : K.IsSymm) (hT : E → Mat I ℝ) (he : K = ∑ e, hT e)
    (hk : ∀ e, Flat (hT e)) (d : E → ℝ) (hd : ∀ e, d e ≤ 1)
    (hf : ∀ e i j, hT e i j ≠ 0 → |f i - f j| ≤ d e) (r : ℝ) :
    penalty K (screen f) r ≤ (∑ e, d e^2) * (sandwich (screen f) (exp (r • K))).trace := by
  rw [penalty,corr_tr (h.smul r).exp h]
  have hx : correction f K = ∑ e, correction f (hT e) := by
    rw [he]
    ext i j
    simp only [correction,Matrix.of_apply,Matrix.sum_apply,Finset.mul_sum]
  rw [hx,read,Finset.mul_sum,trace_sum,Finset.sum_mul]
  exact sum_le_sum (fun e _ => corr_bound (hk e) ((Square.thermal (h.smul r)).sand _)
    (hd e) (hf e))

end Polar
end Half
