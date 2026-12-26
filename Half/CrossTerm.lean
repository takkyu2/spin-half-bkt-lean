module

public import Half.RealDirection
public import QXY.Far
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! The contact terms cancel between two distinct bond probes. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Kubo

open Matrix NormedSpace
open scoped Matrix.Norms.Operator
variable {n k : ℕ} {b c q r : ℝ}

theorem action_formula (c : ℝ) (f : Bond n → ℝ) :
    Clock.response c f * part 0 n c =
      QXY.response c (force 0 c f) (force 0 c f) + (evol 0 n c * contact c f).trace := by
  rw [constitutive]
  have he : deriv (realZ c f) = fun t => (exp (along c f t) * velocity c f t).trace :=
    funext fun t => (pressure_deriv (along_deriv c f t)).deriv
  have h₁ : along c f 0 = QXY.kinetic 0 n c := by simp [along,QXY.kinetic]
  have h₂ : velocity c f 0 = force 0 c f := by simp only [velocity,zero_mul,Real.exp_zero,
    mul_one,force_gen]
  have ht := (traceLinearMap (State 0 n) ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    ((duhamel_deriv (along_deriv c f 0)).mul (velocity_deriv c f))
  rw [he]
  rw [h₁,h₂] at ht
  rw [QXY.response,evol,← trace_add]
  exact ht.deriv

theorem resp_add_left (c : ℝ) (A B C : Op 0 n) :
    QXY.response c (A+B) C = QXY.response c A C + QXY.response c B C := by
  let L := QXY.kinetic 0 n c
  have h : duhamel L (A+B) L = duhamel L A L + duhamel L B L := by
    have he : QXY.bridge L (A+B) L = fun t => QXY.bridge L A L t + QXY.bridge L B L t :=
      funext fun _ => by simp only [QXY.bridge,mul_add,add_mul]
    rw [duhamel,he,intervalIntegral.integral_add
      ((QXY.bridge_cont ..).intervalIntegrable _ _)
      ((QXY.bridge_cont ..).intervalIntegrable _ _)]
    rfl
  unfold QXY.response
  rw [h,add_mul,trace_add]

theorem resp_add_right (c : ℝ) (A B C : Op 0 n) :
    QXY.response c A (B+C) = QXY.response c A B + QXY.response c A C := by
  rw [QXY.response,QXY.response,QXY.response,mul_add,trace_add]

theorem two_contacts (c : ℝ) (f g : Bond n → ℝ) (h : ∀ e, f e = 0 ∨ g e = 0) :
    contact c (f+g) = contact c f + contact c g := by
  rw [contact,contact,contact,← gen_add]
  apply congrArg (gen 0 n)
  funext a
  rcases h a.1 with he|he <;> simp [directed,he]

theorem kubo_pair (c : ℝ) (f g : Bond n → ℝ) (h : ∀ e, f e = 0 ∨ g e = 0) :
    2 * Clock.cov c f g * part 0 n c =
      QXY.response c (force 0 c f) (force 0 c g) + QXY.response c (force 0 c g) (force 0 c f) := by
  have he : force 0 c (f+g) = force 0 c f + force 0 c g := by
    simp only [force,Pi.add_apply,add_smul,sum_add_distrib,smul_add]
  have ht := action_formula c (f+g)
  rw [two_contacts c f g h,he,resp_add_left,resp_add_right,resp_add_right,mul_add,trace_add] at ht
  rw [Clock.cov]
  linarith only [ht,action_formula c f,action_formula c g]

end Kubo
end Half
