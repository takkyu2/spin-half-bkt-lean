module

public import Half.Fill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summing out a whole coarse column gives the bare transfer exactly. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet

open Matrix NormedSpace Polar
open scoped Matrix

variable {n p k a m l : ℕ} {r : ℝ}

open Clock (Ribbon TM Web price bill hRoll vRoll)

open Modes hiding R

variable [NeZero a] [NeZero m] [NeZero l]


theorem resolve_col (h : a*l ≤ side p) (k : ℕ) (r : ℝ) (m : ZMod l × ZMod a → Bool) :
    ∑ i : ZMod l × ZMod a → Bool,
      col k r (fill (place p) (fun y => detector (m y) (i y))) = bare p k r := by
  ext u v
  simp only [Matrix.sum_apply,col,Matrix.of_apply,bare]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  simp only [unit,← Finset.mul_sum]
  congr 1
  refine resolve (fits h) m (fun y => factor (u y) (v y) (w (y-1)) (w y)) ?_
  intro y b
  simp only [factor,← trace_sum,← Finset.mul_sum,complete]

def rearrangeData (a l : ℕ) [NeZero a] :
    Stack a l ≃ (ZMod l → ColorMap a) × (ZMod a → ZMod l × ZMod a → Bool) where
  toFun z := (fun y => (z y).1, fun x u => (z u.1).2 (x,u.2))
  invFun z y := (z.1 y,fun u => z.2 u.1 (y,u.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem letter_total (ha : Even a) (h : a*l ≤ side p) (k : ℕ) (r : ℝ) :
    ∑ z : Stack a l, letter p k r z = bare p k r ^ a := by
  let _ := exists_map ha
  have hn : (Fintype.card (ZMod l → ColorMap a):ℝ) ≠ 0 := by positivity
  rw [← Equiv.sum_comp (rearrangeData a l).symm,Fintype.sum_prod_type]
  have he (m : ZMod l → ColorMap a) : ∑ i, letter p k r ((rearrangeData a l).symm (m,i)) =
      (Fintype.card (ZMod l → ColorMap a) : ℝ)⁻¹ • bare p k r ^ a := by
    unfold letter
    rw [← Finset.smul_sum,← plain (n := a)]
    congr 1
    let F (x : ZMod a) (i : ZMod l × ZMod a → Bool) :=
      col k r (fill (place p) (fun y => detector ((m y.1).val (x,y.2)) (i y)))
    change (∑ v : ZMod a → ZMod l × ZMod a → Bool, chain fun x => F x (v x)) = _
    rw [← chain_sum F]
    simp only [F,resolve_col h]
  simp only [he,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    mul_inv_cancel₀ hn,one_smul]

theorem letter_tr (p k : ℕ) (r : ℝ) (z : Stack a l) :
    (letter p k r z)ᵀ = letter p k r (permute (reflect a) ∘ z) := by
  simp only [letter,transpose_smul,chain_tr,col_tr]
  rfl

theorem letter_rotate (p k : ℕ) (r : ℝ) (z : Stack a l) :
    hol p k true * letter p k r z = letter p k r (rotateData a ∘ z) * hol p k true := by
  rw [letter,letter,Matrix.mul_smul,Matrix.smul_mul]
  congr 1
  apply sew
  intro x
  rw [rotateCol]
  congr 2
  funext y
  simp only [Function.comp_apply,row,fill]
  rw [Function.extend,Function.extend]
  split <;> simp [rotate_input]

end Sheet
end Half
