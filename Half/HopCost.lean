module

public import Half.Tangent
public import QXY.Rectangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The two opposite hopping amplitudes together cost at most one in a thermal state. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

open Matrix NormedSpace
open scoped Matrix ComplexConjugate

variable {X E I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]

theorem slot_car (x : X) :
    siteSpin 0 x false * siteSpin 0 x true + siteSpin 0 x true * siteSpin 0 x false = 1 := by
  simp only [siteSpin,← map_mul,← map_add]
  apply (congrArg (atSlot x) _).trans (map_one _)
  change ladderC 0 * (ladderC 0)ᵀ + (ladderC 0)ᵀ * ladderC 0 = 1
  rw [ladderC_pm,ladderC_mp]
  ext i j
  by_cases h : i = j
  · subst j
    have hi := i.isLt
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with h|h <;> norm_num [h]
  simp [h]

theorem thermal_sq {A : Mat I ℂ} (ha : A.IsHermitian) (B : Mat I ℂ) :
    0 ≤ (exp A * (B*Bᴴ)).trace.re := by
  obtain ⟨C,hc,h⟩ := half_heat ha
  have hx := hs_nn (C*B)
  rw [hs_trace,conjTranspose_mul,hc.eq] at hx
  rw [h,Matrix.mul_assoc C,trace_mul_comm C]
  simpa only [Matrix.mul_assoc] using hx

def backforth (g : Net E X) (e : E) := edgeOp 0 g (e,true) + edgeOp 0 g (e,false)

theorem thermal_hop {A : SpinMat 0 X} (ha : A.IsHermitian) {g : Net E X}
    (hg : NoLoop g) (e : E) :
    (exp A * backforth g e).trace.re ≤ (exp A).trace.re := by
  let x := g e true
  let y := g e false
  have hy : y ≠ x := (hg e).symm
  have h (b : Bool) := thermal_sq ha (siteSpin 0 x b - siteSpin 0 y b)
  have h₁ := h false
  have h₂ := h true
  have hx (a b : Bool) : siteSpin 0 y a * siteSpin 0 x b = siteSpin 0 x b * siteSpin 0 y a :=
    slot_comm hy _ _
  have h₃ := congrArg (fun T => (exp A * T).trace.re) (slot_car x)
  have h₄ := congrArg (fun T => (exp A * T).trace.re) (slot_car y)
  change (exp A * (siteSpin 0 x true * siteSpin 0 y false +
    siteSpin 0 x false * siteSpin 0 y true)).trace.re ≤ _
  simp only [conjTranspose_sub,siteSpin_adjoint,Bool.not_false,Bool.not_true,
    mul_sub,sub_mul,hx,mul_add,mul_one,trace_sub,Complex.sub_re,trace_add,Complex.add_re]
    at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁,h₂,h₃,h₄]

theorem cos_pair (u : ℝ) (b : Bool) :
    spinPhase b u + spinPhase b (-u) = ((2 * Real.cos u : ℝ) : ℂ) := by
  have h : cis u + cis (-u) = ((2 * Real.cos u : ℝ) : ℂ) := by
    rw [← cis_conj,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
    simp [cis,Complex.exp_mul_I]
  cases b
  · exact h
  simpa [spinPhase,add_comm] using h

theorem cost_cos (u : ℝ) : 2*(1-Real.cos u) ≤ u^2 := by
  have h := sq_le_sq.mpr (show |Real.sin (u/2)| ≤ |u/2| from Real.abs_sin_le_abs)
  rw [← show 2*(u/2) = u by ring,Real.cos_two_mul',show 2*(u/2) = u by ring]
  linarith [Real.sin_sq_add_cos_sq (u/2)]

end Half
