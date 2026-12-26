module

public import Half.BandOp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Finite subprobabilities and exponential estimates with additive exponents. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

structure Mass (Ω : Type) [Fintype Ω] where
  val : Ω → ℝ
  nn : ∀ z, 0 ≤ val z
  total : ∑ z, val z ≤ 1

namespace Mass

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J] {p : Mass Ω} {f g : Ω → ℝ}
  {x y s t c d r : ℝ}


def avg (p : Mass Ω) (f : Ω → ℝ) := ∑ z, p.val z * f z

def sumExp (p : Mass Ω) (f : Ω → ℝ) := p.avg fun z => Real.exp (f z)

def Cost (p : Mass Ω) (f : Ω → ℝ) (c : ℝ) := p.sumExp f ≤ Real.exp c

theorem sumExp_nn (p : Mass Ω) (f : Ω → ℝ) : 0 ≤ p.sumExp f :=
  sum_nonneg fun z _ => mul_nonneg (p.nn z) (Real.exp_pos _).le

theorem Cost.mono (h : p.Cost f c) (h₁ : ∀ z, g z ≤ f z) (h₂ : c ≤ d) : p.Cost g d :=
  (le_trans (b := p.sumExp f) (sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h₁ z)) (p.nn _))
    (le_trans h (Real.exp_le_exp.mpr h₂)))

theorem Cost.weaken (h : p.Cost f c) (he : c ≤ d) : p.Cost f d :=
  h.mono (fun _ => le_rfl) he

theorem zero (p : Mass Ω) : p.Cost (fun _ => 0) 0 := by
  simpa only [Cost,sumExp,avg,Real.exp_zero,mul_one] using! p.total

theorem Cost.plus (h : p.Cost f c) (d : ℝ) : p.Cost (fun z => f z + d) (c+d) := by
  simpa only [Cost,sumExp,avg,Real.exp_add,← mul_assoc,← Finset.sum_mul] using!
    mul_le_mul_of_nonneg_right (show p.sumExp f ≤ _ from h) (Real.exp_pos d).le

theorem cost_iff : p.Cost f c ↔ p.sumExp (fun z => f z - c) ≤ 1 := by
  simp only [Cost,sumExp,avg,Real.exp_sub,← mul_div_assoc,← Finset.sum_div,
    div_le_iff₀ (Real.exp_pos c),one_mul]

theorem Cost.center (h : p.Cost f c) :
    p.sumExp (fun z => f z - c) ≤ 1 := cost_iff.mp h

theorem avg_le (p : Mass Ω) (h : ∀ z, f z ≤ g z) : p.avg f ≤ p.avg g :=
  sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (p.nn _)

theorem avg_sum (p : Mass Ω) (q : I → ℝ) (g : I → Ω → ℝ) :
    p.avg (fun z => ∑ i, q i * g i z) = ∑ i, q i * p.avg (g i) := by
  simp only [avg,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun z _ => mul_left_comm ..

theorem holder (p : Mass Ω) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1)
    (F : I → Ω → ℝ) (C : I → ℝ) (h : ∀ i, p.Cost (F i) (C i))
    (hf : ∀ z, f z ≤ ∑ i, w i * F i z) (hc : ∑ i, w i * C i ≤ c) : p.Cost f c := by
  rw [cost_iff]
  let u := 1 - ∑ i, w i
  let v : Option I → ℝ := fun i => i.elim u w
  let a : Option I → Ω → ℝ := fun i z => i.elim 0 fun j => F j z - C j
  have hv (i) : 0 ≤ v i := by cases i; exact sub_nonneg.mpr hs; exact hw _
  have ht : ∑ i, v i = 1 := by rw [Fintype.sum_option]; change u + ∑ i, w i = _; unfold u; ring
  have he (z) : Real.exp (f z-c) ≤ ∑ i, v i * Real.exp (a i z) := by
    refine le_trans (Real.exp_le_exp.mpr ?_) (convexOn_exp.map_sum_le (w := v)
      (p := fun i => a i z) (fun i _ => hv i) ht (fun _ _ => Set.mem_univ _))
    rw [Fintype.sum_option]
    simp only [smul_eq_mul,v,a,Option.elim,mul_zero,zero_add,mul_sub,sum_sub_distrib]
    exact sub_le_sub (hf z) hc
  apply le_trans (avg_le p he)
  rw [avg_sum p v (fun i z => Real.exp (a i z))]
  refine le_trans (sum_le_sum (fun i _ => ?_)) ht.le
  apply mul_le_of_le_one_right (hv i)
  cases i with
  | none => simpa only [a,Option.elim,Real.exp_zero,avg,mul_one] using! p.total
  | some i => exact (h i).center

end Mass
end Half
