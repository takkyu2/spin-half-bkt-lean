module

public import Half.Planar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A thermal trace tangent with an arbitrary trial matrix. -/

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


open scoped Matrix.Norms.Operator

variable {A B : Mat I ℂ}

theorem variational (ha : A.IsHermitian) (hb : B.IsHermitian) (V : Mat I ℂ) :
    (exp A * (Vᴴ * B * V - Vᴴ * V * A + Vᴴ * V)).trace.re ≤
      (exp B * (V * Vᴴ)).trace.re := by
  let W := B*V - V*A
  have hd : Differentiable ℝ (bridge A B V V) := fun x => (bridge_deriv ..).differentiableAt
  have hm : Monotone (bridge A B W V) := by
    rw [show bridge A B W V = bridge A B V W by funext; apply bridge_symm ha hb]
    apply monotone_of_deriv_nonneg (fun x => (bridge_deriv ..).differentiableAt)
    intro x
    rw [(bridge_deriv ..).deriv]
    exact bridge_nn ha hb W x
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope (bridge A B V V) zero_lt_one
    hd.continuous.continuousOn hd.differentiableOn
  rw [(bridge_deriv ..).deriv,sub_zero,div_one] at he
  have ht := (hm hx.1.le).trans he.le
  simp only [bridge,zero_smul,exp_zero,one_mul,sub_zero,one_smul,sub_self,mul_one,W] at ht
  rw [trace_mul_comm ((B*V-V*A)*exp A),← Matrix.mul_assoc,
    trace_mul_comm _ (exp A),trace_mul_comm (V*exp A),← Matrix.mul_assoc Vᴴ V,
    trace_mul_comm (Vᴴ*V)] at ht
  rw [mul_add,trace_add,Complex.add_re]
  apply add_le_of_le_sub_right
  simpa only [mul_sub,Matrix.mul_assoc] using ht

variable {K L : Mat I ℝ}

theorem lift_symm (h : K.IsSymm) : (complexify K).IsHermitian :=
  (real_conjTranspose K).trans (congrArg complexify h.eq)

theorem tangent_R (h : K.IsSymm) (g : L.IsSymm) (V : Mat I ℝ) :
    (exp K * (Vᵀ * L * V - Vᵀ * V * K + Vᵀ * V)).trace ≤
      (exp L * (V * Vᵀ)).trace := by
  have hh := variational (lift_symm h) (lift_symm g) (complexify V)
  have hx : (complexify V)ᴴ = complexify Vᵀ := real_conjTranspose V
  simpa only [hx,← complexify_exp,← map_mul,← map_sub,← map_add,
    complexify_trace,Complex.ofReal_re] using hh

theorem shifted (h : K.IsSymm) (g : L.IsSymm) (V : Mat I ℝ) (t : ℝ) :
    (exp K * (Vᵀ * L * V - Vᵀ * V * K)).trace + (1+t) * (exp K * (Vᵀ * V)).trace ≤
      Real.exp t * (exp L * (V * Vᵀ)).trace := by
  have hh := tangent_R h (g.add ((show (1:Mat I ℝ).IsSymm from isSymm_one).smul t)) V
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
    exp_scalar_r,Matrix.mul_smul,mul_one,Matrix.smul_mul,trace_smul,smul_eq_mul] at hh
  simp only [mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,trace_smul,
    smul_eq_mul,trace_add,mul_sub,trace_sub] at hh ⊢
  linarith

end Polar
end Half
