module

public import Half.CableTrace
public import Half.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Passing the seam through an arbitrary product of one-site insertions. -/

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


theorem carry (A : Coord p → Q) (r : ℝ) (u v w : Ribbon p k) :
    unit r A u v w = fee true u * fee true v *
      unit r (quarter ∘ A) (R p k true u) (R p k true v) (R p k true w) := by
  unfold unit
  have hf : ∏ y, charge true (w (y-1)) = fee true w :=
    Equiv.prod_comp (Equiv.subRight 1) (fun y => charge true (w y))
  simp only [R_bill]
  conv_lhs =>
    enter [2,2,y]
    rw [rotateFactor]
  simp only [prod_mul_distrib,hf]
  change _ * (fee true u * fee true v * fee true w * fee true w * _) = _
  rw [show fee true u * fee true v * fee true w * fee true w =
      fee true u * fee true v by rw [mul_assoc,fee_sq,mul_one]]
  rw [mul_left_comm]
  rfl

theorem rotateCol (A : Coord p → Q) (r : ℝ) (k : ℕ) :
    hol p k true * col k r A = col k r (quarter ∘ A) * hol p k true := by
  have he : col k r A = (hol p k true)ᵀ * (col k r (quarter ∘ A) * hol p k true) := by
    ext u v
    rw [Matrix.mul_apply]
    simp only [transpose_apply,hol_col]
    have hx : ∀ x, hol p k true x u = if R p k true u = x then fee true u else 0 := fun _ => rfl
    simp only [hx,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
    simp only [col,Matrix.of_apply,
      Finset.sum_mul,Finset.mul_sum]
    exact Fintype.sum_equiv (R p k true) _ _ fun w => by rw [carry A]; ring
  rw [he,← Matrix.mul_assoc,mul_eq_one_comm.mp (hol_orth ..),one_mul]

theorem rotateBare (p k : ℕ) (r : ℝ) :
    hol p k true * bare p k r = bare p k r * hol p k true := by
  simpa only [Function.comp_def,map_one] using! rotateCol (fun _ : Coord p => 1) r k

variable {D : Type} [Fintype D] [DecidableEq D]

theorem sew {n : ℕ} [NeZero n] (M : Mat D ℝ) (F G : ZMod n → Mat D ℝ)
    (h : ∀ x, M * F x = G x * M) : M * chain F = chain G * M := by
  have aux (l : List (ZMod n)) : M * (l.map F).prod = (l.map G).prod * M := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons,List.prod_cons]
      rw [← mul_assoc,h,mul_assoc,ih,mul_assoc]
  simpa only [List.map_ofFn,chain] using! aux (List.ofFn (idx n))

end Sheet
end Half
