module

public import Half.OddCost
public import Half.EndCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Uniform control of oscillatory sums also on odd tori. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

open scoped Matrix
open Cylinder

namespace Wave

variable {N l m i j u : ℕ} {q r : ℝ}


theorem abscost (hc : 0 ≤ c) (hl : 0 < l) (hn : 2*(2*l+1) ≤ side n) :
    ∀ᶠ k in atTop, ∀ {I : Type} [Fintype I] (w a b : I → ℝ),
       (∀ z, 0 ≤ w z) → (∀ i j, raw n k c i j = ∑ z, w z * (a z ^ i * b z ^ j)) →
       ∑ z, w z * |a z ^ (2*l) * b z ^ (side n-1-(2*l+1))| ≤
        expense c n l * bulk c n ^ side n := by
  let i := (side n-1-(2*l+1))/2
  let j := side n-1-(2*l+1)-i
  have hi : l ≤ i := by unfold i; omega
  have hj : l ≤ j := by unfold j i; omega
  have hu : i+j = side n-1-(2*l+1) := by unfold i j; omega
  filter_upwards [expense_bound hc hl hi (by unfold i; omega : side n ≤ 2*(2*l+2*i+2)),
    expense_bound hc hl hj (by unfold j i; omega : side n ≤ 2*(2*l+2*j+2))] with k ha hb
  intro I inst w a b hw ht
  have he := sch (a := a) (b := b) hw l i j
  rw [← ht,← ht,hu] at he
  have hpos := mul_pos (expense_pos hc n l) (pow_pos (bulk_pos hc n) (side n))
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hpos.le
  have hh : 0 ≤ raw n k c (2*l) (2*j) := by rw [raw_even]; exact H_nn ..
  refine he.trans ((mul_le_mul ha hb hh
    (mul_pos (expense_pos hc n l) (pow_pos (bulk_pos hc n) _)).le).trans_eq ?_)
  rw [mul_mul_mul_comm,← pow_add,show 2*l+2*i+2+(2*l+2*j+2) = side n*2 by omega,
    pow_mul,← sq,mul_pow]

theorem clock_tail (hc : 0 ≤ c) (hl : 0 < l) (hn : 2*(2*l+1) ≤ side n)
    (hq : q ∈ Set.Ioo 0 Real.pi) :
    ∀ᶠ k in atTop, margin q * |poly c n n k q (Ico (2*l+1) (side n+1-(2*l+1)))| ≤
      4*(expense c n l * bulk c n ^ side n) := by
  filter_upwards [abscost hc hl hn] with k h
  obtain ⟨w,a,b,hw,hf⟩ := raw_expand n k c
  let d := 2*l+1
  have hx := h w a b hw hf
  have hy := h w b a hw (by intro i j; rw [raw_symm,hf]; exact sum_congr rfl fun z _ => by rw [mul_comm (a z ^ j)])
  have h₀ : 1 ≤ d := by unfold d; omega
  have h₁ : 4 ≤ side n := by unfold side; omega
  have he := sum_le_sum (s := univ) fun z _ =>
    mul_le_mul_of_nonneg_left (two_ends (a z) (b z) hq h₀ h₁ hn) (hw z)
  have hz (z) : kernel (a z) (b z) (side n) (side n-d) = kernel (b z) (a z) (side n) d := by
    rw [kernel,kernel,show side n-d-1 = side n-1-d by omega,
      show side n-1-(side n-d)=d-1 by unfold d; omega,mul_comm]
  simp only [hz,mul_left_comm (w _) 2,mul_add,sum_add_distrib] at he
  unfold poly
  simp only [hf,Finset.mul_sum]
  rw [sum_comm]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (margin_pos hq).le).trans ?_
  simp_rw [mul_left_comm _ (w _),← Finset.mul_sum,abs_mul,abs_of_nonneg (hw _)]
  rw [Finset.mul_sum]
  refine le_trans (sum_le_sum fun z _ => by rw [mul_left_comm (margin q) (w z)]; exact le_rfl)
    (he.trans ?_)
  simp only [kernel,d,Nat.add_sub_cancel,← Finset.mul_sum] at *
  linarith only [hx,hy]

end Wave

end Clock
end Half
