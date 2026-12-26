module

public import Half.Border
public import Half.Sandwich
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Real Hilbert-Schmidt trace inequality for cuts of any multiplicity. -/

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

set_option synthInstance.maxSize 512

variable {U : Type} [Fintype U] [Nonempty U] {w q j : ℕ} [NeZero w] [NeZero q] [NeZero j]

open Form Cylinder

variable (hr : Ready r a) (g : a*l ≤ side p) {c d t : ℝ}


open Clock (size2 size_sum size_nn)

variable {I : Type} [Fintype I]

theorem hs_mul (A B : Mat I ℝ) : size2 (A*B) ≤ size2 A * size2 B := by
  simp only [size_sum,Fintype.sum_prod_type,Matrix.mul_apply]
  rw [sum_comm (f := fun i j => B i j ^ 2),Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact sum_le_sum fun j _ => sum_mul_sq_le_sq_mul_sq ..

variable [DecidableEq I]

theorem hs_chain (v : List (Mat I ℝ)) (h : v ≠ []) :
    size2 v.prod ≤ (v.map size2).prod := by
  induction v with
  | nil => contradiction
  | cons A l ih =>
    by_cases he : l = []
    · simp [he]
    rw [List.prod_cons,List.map_cons,List.prod_cons]
    exact (hs_mul A l.prod).trans (mul_le_mul_of_nonneg_left (ih he) (size_nn _))

theorem hs_list (v : List (Mat I ℝ)) (h : 2 ≤ v.length) :
    v.prod.trace ^ 2 ≤ (v.map size2).prod := by
  cases v with
  | nil => simp at h
  | cons A l =>
    have he : l ≠ [] := fun e => by simp [e] at h
    rw [List.prod_cons,List.map_cons,List.prod_cons]
    exact (Clock.cs' A l.prod).trans (mul_le_mul_of_nonneg_left (hs_chain l he) (size_nn _))

theorem hs (hj : 2 ≤ j) (f : ZMod j → Mat I ℝ) :
    (chain f).trace ^ 2 ≤ ∏ i, size2 (f i) := by
  refine (hs_list _ (by simpa using! hj : 2 ≤ (List.ofFn (f ∘ idx j)).length)).trans_eq ?_
  rw [List.map_ofFn,← Equiv.prod_comp (idx j),Fin.prod_ofFn]
  rfl

theorem hs_moment (A : Mat I ℝ) : size2 A = moment A 1 := by rw [Form.moment,pow_one]; rfl

end Sheet
end Half
