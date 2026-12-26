module

public import Half.Static
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FunProp

/-! Rotation of finite-dimensional partition functions from real fields to phases. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Kubo

open Matrix NormedSpace
open scoped Matrix.Norms.Operator
variable {n k : ℕ} {b c q r : ℝ}

theorem rotate (Z : ℂ → ℂ) (h : ContDiff ℂ 2 Z) (a : ℂ) :
    deriv (deriv fun t : ℝ => (Z (t*a)).re) 0 =
      (deriv (deriv Z) 0 * (a*a)).re := by
  have h₁ (z : ℂ) := (h.differentiable (by norm_num) z).hasDerivAt
  have h₂ (z : ℂ) := (h.differentiable_deriv_two z).hasDerivAt
  have he : deriv (fun t : ℝ => (Z (t*a)).re) = fun t : ℝ => (deriv Z (t*a) * a).re := by
    funext t
    have ht := (h₁ ((t:ℂ)*a)).comp (t:ℂ) ((hasDerivAt_id' (t:ℂ)).mul_const a)
    simpa only [Function.comp_def,one_mul] using! ht.real_of_complex.deriv
  rw [he]
  have hh := ((h₂ (((0:ℝ):ℂ)*a)).comp ((0:ℝ):ℂ)
    ((hasDerivAt_id' ((0:ℝ):ℂ)).mul_const a)).mul_const a
  simpa only [Function.comp_def,one_mul,Complex.ofReal_zero,zero_mul,mul_assoc] using!
    hh.real_of_complex.deriv

theorem quarter (Z : ℂ → ℂ) (h : ContDiff ℂ 2 Z) :
    deriv (deriv fun t : ℝ => (Z (t*Complex.I)).re) 0 =
      -deriv (deriv fun t : ℝ => (Z t).re) 0 := by
  have ht := rotate Z h 1
  simp only [mul_one] at ht
  rw [rotate Z h Complex.I,ht,Complex.I_mul_I,mul_neg,mul_one,Complex.neg_re]

def potential (c : ℝ) (f : Bond n → ℝ) (z : ℂ) : COp 0 n :=
  ∑ a, ((c:ℂ) * Complex.exp (z * (directed f a : ℂ))) • complexify (hop 0 a)

def pressure (c : ℝ) (f : Bond n → ℝ) (z : ℂ) :=
  (exp (potential c f z)).trace

theorem entire (c : ℝ) (f : Bond n → ℝ) : ContDiff ℂ 2 (pressure c f) := by
  have hp : ContDiff ℂ 2 (potential c f) := by
    unfold potential
    apply ContDiff.sum
    intro a _
    apply ContDiff.smul (f := fun x : ℂ => (c:ℂ) * Complex.exp (x * (directed f a : ℂ)))
      (g := fun _ => complexify (hop 0 a)) _ contDiff_const
    apply ContDiff.mul contDiff_const
    apply ContDiff.cexp
    exact contDiff_id.mul contDiff_const
  have he : ContDiff ℂ 2 (exp : COp 0 n → COp 0 n) :=
    contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic x).contDiffAt
  exact (traceLinearMap _ ℂ ℂ).toContinuousLinearMap.contDiff.comp (he.comp hp)
end Kubo
end Half
