module

public import QXY.ThermalHS
public import QXY.LieRotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Two-time tangent inequality for complex Hermitian matrices. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

open Matrix NormedSpace
open scoped Matrix.Norms.Operator ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Mat I ℂ}

def bridge (A B T U : Mat I ℂ) (x : ℝ) :=
  (exp (x • B)*T*exp ((1-x) • A)*Uᴴ).trace.re

theorem bridge_deriv (A B T U : Mat I ℂ) (x : ℝ) :
    HasDerivAt (bridge A B T U) (bridge A B (B*T-T*A) U x) x := by
  have he : HasDerivAt (fun z : ℝ => exp ((1-z) • A)) (-(A*exp ((1-x) • A))) x := by
    have h := (hasDerivAt_exp_smul_const' A (1-x)).scomp x
      ((hasDerivAt_id' x).const_sub 1)
    rw [neg_smul,one_smul] at h
    exact h
  have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    ((traceLinearMap I ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
    ((((hasDerivAt_exp_smul_const B x).mul_const T).mul he).mul_const Uᴴ))
  convert hh using 1
  · rfl
  change (exp (x • B)*(B*T-T*A)*exp ((1-x) • A)*Uᴴ).trace.re =
    ((exp (x • B)*B*T*exp ((1-x) • A)+exp (x • B)*T* -(A*exp ((1-x) • A)))*Uᴴ).trace.re
  simp only [Matrix.mul_assoc,mul_add,mul_neg,neg_mul,sub_eq_add_neg,add_mul]

theorem bridge_symm (ha : A.IsHermitian) (hb : B.IsHermitian) (T U : Mat I ℂ) (x : ℝ) :
    bridge A B T U x = bridge A B U T x := by
  have hx := (hb.smul (show IsSelfAdjoint x from rfl)).exp
  have hy := (ha.smul (show IsSelfAdjoint (1-x) from rfl)).exp
  unfold bridge
  rw [← Complex.conj_re,← Complex.star_def,← trace_conjTranspose,
    conjTranspose_mul,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hx.eq,hy.eq]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (exp _)]
  simp only [Matrix.mul_assoc]

theorem bridge_nn (ha : A.IsHermitian) (hb : B.IsHermitian) (T : Mat I ℂ) (x : ℝ) :
    0 ≤ bridge A B T T x := by
  obtain ⟨C,hc,h₁⟩ := half_heat (hb.smul (show IsSelfAdjoint x from rfl))
  obtain ⟨D,hd,h₂⟩ := half_heat (ha.smul (show IsSelfAdjoint (1-x) from rfl))
  have hk := hs_nn (C*T*D)
  rw [bridge,h₁,h₂]
  rw [hs_trace,conjTranspose_mul,conjTranspose_mul,hc.eq,hd.eq] at hk
  simp only [Matrix.mul_assoc] at hk ⊢
  rw [trace_mul_comm C]
  simpa only [Matrix.mul_assoc] using hk

theorem tangent (ha : A.IsHermitian) (hb : B.IsHermitian) :
    (exp A * (B-A)).trace.re + (exp A).trace.re ≤ (exp B).trace.re := by
  let V := B-A
  have hd : Differentiable ℝ (bridge A B 1 1) := fun x => (bridge_deriv ..).differentiableAt
  have hm : Monotone (bridge A B V 1) := by
    rw [show bridge A B V 1 = bridge A B 1 V by funext; apply bridge_symm ha hb]
    apply monotone_of_deriv_nonneg (fun x => (bridge_deriv ..).differentiableAt)
    intro x
    rw [(bridge_deriv ..).deriv,mul_one,one_mul]
    exact bridge_nn ha hb V x
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope (bridge A B 1 1) zero_lt_one
    hd.continuous.continuousOn hd.differentiableOn
  rw [(bridge_deriv ..).deriv,sub_zero,div_one,mul_one,one_mul] at he
  have h := (hm hx.1.le).trans he.le
  simp only [bridge,zero_smul,exp_zero,one_mul,sub_zero,one_smul,sub_self,mul_one,
    conjTranspose_one,V] at h
  rw [trace_mul_comm]
  exact le_sub_iff_add_le.mp h

theorem tangent_shift (ha : A.IsHermitian) (hb : B.IsHermitian) (r : ℝ) :
    (exp A * (B-A)).trace.re + (1+r)*(exp A).trace.re ≤ Real.exp r*(exp B).trace.re := by
  have h := tangent ha (hb.add ((isHermitian_one (n := I) (α := ℂ)).smul
    (show IsSelfAdjoint (r:ℂ) by simp [IsSelfAdjoint])))
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
    exp_scalar_c,Matrix.mul_smul,mul_one,trace_smul,smul_eq_mul,← Complex.ofReal_exp,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_sub_right_comm,mul_add,Matrix.mul_smul,mul_one,trace_add,
    trace_smul,smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
  linarith only [h]

end Half
