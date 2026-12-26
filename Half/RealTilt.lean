module

public import Half.Second
public import QXY.High
public import QXY.BoxPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Real directed fugacities on a rectangular torus and a uniform subgaussian window. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

open NormedSpace
open scoped Matrix

variable {E X : Type} [Fintype X] [DecidableEq X] [Fintype E]

theorem symmetrize {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (A : Mat I ℂ)
    (h : ∀ i j, (A i j).im = 0) :
    (exp A).trace.re ≤ (exp ((1/2:ℂ) • A + (1/2:ℂ) • Aᴴ)).trace.re := by
  let M := A.map Complex.re
  have he : A = complexify M := by
    ext i j
    exact Complex.ext rfl (h i j)
  have hf : (1/2:ℂ) • A + (1/2:ℂ) • Aᴴ = complexify (symmPart M) := by
    rw [he,show (complexify M)ᴴ = complexify Mᵀ from real_conjTranspose M]
    ext i j
    simp [complexify_apply,symmPart]
  rw [hf,he,← complexify_exp,← complexify_exp,complexify_trace,complexify_trace,
    Complex.ofReal_re,Complex.ofReal_re]
  simpa using insertion (one_bound I) zero_le_one M

def mean (v : E × Bool → ℝ) (e : E) := (v (e,true) + v (e,false))/2

def unoriented (w : E → ℝ) : Tags E := fun a => w a.1

theorem real_part {g : Net E X} (hg : NoLoop g) (c : ℝ) (v : E × Bool → ℝ) :
    netZ 0 c g (fun a => v a) ≤ netZ 0 c g (unoriented (mean v)) := by
  let A := network 0 c g (fun a => v a)
  have he : (1/2:ℂ) • A + (1/2:ℂ) • Aᴴ = network 0 c g (unoriented (mean v)) := by
    simp only [A,network,install,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
      conjTranspose_sum,Fintype.sum_prod_type,Fintype.sum_bool,conjTranspose_add,
      edge_adjoint 0 hg,Bool.not_false,Bool.not_true,unoriented,mean,Complex.ofReal_div,
      Complex.ofReal_add,Complex.ofReal_ofNat,Finset.smul_sum,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    module
  apply le_trans (b := (exp ((1/2:ℂ) • A + (1/2:ℂ) • Aᴴ)).trace.re)
  · apply symmetrize
    intro i j
    simp only [install,Matrix.smul_apply,smul_eq_mul,Complex.mul_im,
      Complex.ofReal_im,zero_mul,add_zero,Matrix.sum_apply,Complex.im_sum]
    apply mul_eq_zero_of_right
    refine sum_eq_zero fun a _ => ?_
    have hh : RealNN (edgeOp 0 g a i j) := by
      rw [edgeOp,Matrix.mul_apply]
      exact realNN_sum fun _ _ => (spin_entries _ _ _ _ _).mul (spin_entries _ _ _ _ _)
    rw [hh.im,mul_zero]
  rw [he]
  exact le_rfl

theorem real_price {g : Net E X} (hg : NoLoop g) (hc : 0 ≤ c) {w : E → ℝ}
    (hw : ∀ e, 1 ≤ w e) :
    netZ 0 c g (unoriented w) ≤ Real.exp (c * ∑ e, (w e - 1)) * netZ 0 c g (neutral E) := by
  let A := network 0 c g (unoriented w)
  let B := network 0 c g (neutral E)
  let r := c * ∑ e, (w e - 1)
  have hp : Paired (unoriented w) := by intro e b; simp [unoriented]
  have ha : A.IsHermitian := network_hermitian 0 c hg hp
  have hb : B.IsHermitian := network_hermitian 0 c hg (neutral_paired _)
  have he : A-B = (c:ℂ) • ∑ e, ((w e - 1:ℝ):ℂ) • backforth g e := by
    simp only [A,B,network,install,← smul_sub,Fintype.sum_prod_type,Fintype.sum_bool,
      neutral,unoriented,← sum_sub_distrib,Complex.ofReal_sub,Complex.ofReal_one,backforth]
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

theorem tilt_le (hc : 0 ≤ c) {f : Edge n p → ℝ} (hf : ∀ e, |f e| ≤ 1) :
    netZ 0 c (gridNet n p) (tilted f) / freeZ 0 c n p ≤ Real.exp (c * ∑ e, f e ^ 2) := by
  let v (a : Edge n p × Bool) := Real.exp (f a.1 * signStep a.2)
  have he (e : Edge n p) : mean v e = Real.cosh (f e) := by
    simp [mean,v,signStep,Real.cosh_eq,add_comm]
  rw [div_le_iff₀ (freeZ_pos ..)]
  refine (real_part (grid_noloop n p) c v).trans ((real_price (grid_noloop n p) hc
    (fun e => (Real.one_le_cosh _).trans_eq (he e).symm)).trans ?_)
  rw [← freeZ_eq]
  apply mul_le_mul_of_nonneg_right _ (freeZ_pos ..).le
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sum_le_sum fun e _ => by rw [he]; exact cosh_loss (hf e)) hc)

end Clock
end Half
