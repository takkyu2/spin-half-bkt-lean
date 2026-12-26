module

public import Half.SignCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! A real similarity transformation and comparison with a weighted baseline. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Mix

open Matrix NormedSpace

variable {X E D I : Type} [Fintype X] [DecidableEq X] [Fintype E] [Fintype D] [DecidableEq D]
  [Fintype I] {c : ℝ} {n p : ℕ}


open Clock

theorem extra_price {g : Net E X} (hg : NoLoop g) (hc : 0 ≤ c) {w u : E → ℝ}
    (hw : ∀ e, u e ≤ w e) :
    netZ 0 c g (unoriented w) ≤ Real.exp (c * ∑ e, (w e - u e)) * netZ 0 c g (unoriented u) := by
  let A := network 0 c g (unoriented w)
  let B := network 0 c g (unoriented u)
  let r := c * ∑ e, (w e - u e)
  have hp : Paired (unoriented w) := by intro e b; simp [unoriented]
  have ha : A.IsHermitian := network_hermitian 0 c hg hp
  have hb : B.IsHermitian := network_hermitian 0 c hg (by intro e b; simp [unoriented])
  have he : A-B = (c:ℂ) • ∑ e, ((w e - u e:ℝ):ℂ) • backforth g e := by
    simp only [A,B,network,install,← smul_sub,Fintype.sum_prod_type,Fintype.sum_bool,
      unoriented,← sum_sub_distrib,Complex.ofReal_sub,backforth]
    congr 1
    exact sum_congr rfl fun e _ => by module
  have ht : (exp A * (A-B)).trace.re ≤ r * (exp A).trace.re := by
    rw [he,Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    unfold r
    rw [mul_assoc,Finset.sum_mul,Finset.mul_sum,trace_sum,Complex.re_sum]
    apply mul_le_mul_of_nonneg_left _ hc
    refine sum_le_sum fun e _ => ?_
    rw [Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    exact mul_le_mul_of_nonneg_left (thermal_hop ha hg e) (sub_nonneg.mpr (hw e))
  have hh := tangent_shift ha hb r
  simp only [mul_sub,trace_sub,Complex.sub_re] at ht hh
  change (exp A).trace.re ≤ Real.exp r * (exp B).trace.re
  linarith only [ht,hh]


def diag (f : X → ℝ) : SpinMat 0 X :=
  diagonal fun σ => (Real.exp (phaseCharge f σ) : ℂ)

theorem diag_site (f : X → ℝ) (x : X) (b : Bool) :
    diag f * siteSpin 0 x b =
    (Real.exp (f x * signStep b) : ℂ) • siteSpin 0 x b * diag f := by
  ext σ τ
  rw [diag,diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul]
  by_cases h : siteSpin 0 x b σ τ = 0
  · simp [h]
  rw [phaseCharge_site 0 f x b h,Real.exp_add,Complex.ofReal_mul]
  cases b <;> simp [signStep] <;> ring

omit [Fintype E] in
theorem diag_edge (f : X → ℝ) (g : Net E X) (e : E) (b : Bool) :
    diag f * edgeOp 0 g (e,b) =
      (Real.exp ((f (g e true) - f (g e false)) * signStep b) : ℂ) •
      edgeOp 0 g (e,b) * diag f := by
  rw [edgeOp,← mul_assoc,diag_site,mul_assoc,diag_site,← mul_assoc,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,← Complex.ofReal_mul,← Real.exp_add,signStep_not,
    Int.cast_neg,mul_neg,← sub_eq_add_neg,← sub_mul]

theorem real_gauge (c : ℝ) (g : Net E X) (f : X → ℝ) {u v : Tags E}
    (h : ∀ e b, u (e,b) * Real.exp ((f (g e true) - f (g e false)) * signStep b) = v (e,b)) :
    netZ 0 c g u = netZ 0 c g v := by
  let A := network 0 c g u
  let B := network 0 c g v
  have he : diag f * A = B * diag f := by
    simp only [A,B,network,install,Matrix.mul_smul,Matrix.smul_mul,Finset.mul_sum,Finset.sum_mul]
    congr 1
    refine sum_congr rfl fun ⟨e,b⟩ _ => ?_
    rw [diag_edge,Matrix.smul_mul,smul_smul,h]
  change (exp A).trace.re = (exp B).trace.re
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have hx := congrArg (fun M => M i i) (exp_pass he)
  simp only [diag,diagonal_mul,mul_diagonal] at hx
  rw [mul_comm ((exp B) i i)] at hx
  exact mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos _).ne') hx


end Mix
end Half
