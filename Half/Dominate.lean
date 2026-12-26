module

public import Half.FoldTerms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! Two-sign comparison for inserted heat kernels in the folded cone. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

open NormedSpace Matrix
open scoped Matrix.Norms.Operator

namespace Fold
variable {X I : Type} [Fintype X] [DecidableEq X]
  {f : Fold X} {A B C D : SpinMat 0 X}

def Dom (f : Fold X) (A B : SpinMat 0 X) := f.Pos (A+B) ∧ f.Pos (A-B)

theorem Dom.add (h : f.Dom A B) (k : f.Dom C D) : f.Dom (A+C) (B+D) := by
  constructor
  · rw [add_add_add_comm]; exact h.1.add k.1
  rw [add_sub_add_comm]; exact h.2.add k.2

theorem Dom.mul (h : f.Dom A B) (k : f.Dom C D) : f.Dom (A*C) (B*D) := by
  have hr : RealNN (1/2:ℂ) := ⟨1/2,by norm_num,by norm_num⟩
  constructor
  · have he : A*C + B*D = (1/2:ℂ) • ((A+B)*(C+D) + (A-B)*(C-D)) := by
      simp only [add_mul,mul_add,sub_mul,mul_sub]
      module
    rw [he]
    exact Pos.smul hr ((h.1.mul k.1).add (h.2.mul k.2))
  have he : A*C - B*D = (1/2:ℂ) • ((A+B)*(C-D) + (A-B)*(C+D)) := by
    simp only [add_mul,mul_add,sub_mul,mul_sub]
    module
  rw [he]
  exact Pos.smul hr ((h.1.mul k.2).add (h.2.mul k.1))

theorem Dom.powers (h : f.Dom A B) (k : f.Dom C D) (n : ℕ) :
    f.Dom (A^n*C) (B^n*D) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
    exact h.mul ih

theorem Dom.sum [Fintype I] {T U : I → SpinMat 0 X} (h : ∀ i, f.Dom (T i) (U i)) :
    f.Dom (∑ i, T i) (∑ i, U i) := by
  constructor
  · rw [← sum_add_distrib]; exact Pos.sum fun i => (h i).1
  rw [← sum_sub_distrib]; exact Pos.sum fun i => (h i).2

theorem Dom.smul (h : f.Dom A B) {c : ℝ} (hc : 0 ≤ c) :
    f.Dom ((c:ℂ) • A) ((c:ℂ) • B) := by
  constructor
  · rw [← smul_add]; exact Pos.smul ⟨c,hc,rfl⟩ h.1
  rw [← smul_sub]; exact Pos.smul ⟨c,hc,rfl⟩ h.2

theorem Dom.heat (h : f.Dom A B) (k : f.Dom C D) :
    (exp B * D).trace.re ≤ (exp A * C).trace.re := by
  have hs (M T : SpinMat 0 X) := Complex.reCLM.hasSum
    (((exp_series_hasSum_exp' (𝕂 := ℂ) M).mul_right T).matrix_trace)
  refine hasSum_le ?_ (hs B D) (hs A C)
  intro n
  have ht := ((h.powers k n).smul (show 0 ≤ (n.factorial:ℝ)⁻¹ by positivity)).2.tr
  rw [trace_sub,Complex.sub_re,Complex.ofReal_inv,Complex.ofReal_natCast] at ht
  change (((n.factorial:ℂ)⁻¹ • B^n)*D).trace.re ≤ (((n.factorial:ℂ)⁻¹ • A^n)*C).trace.re
  rw [Matrix.smul_mul,Matrix.smul_mul]
  exact sub_nonneg.mp ht

end Fold
end Half
