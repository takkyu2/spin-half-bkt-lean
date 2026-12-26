module

public import Half.Discount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Controlling a signed permutation by the diagonal of an arbitrary positive state. -/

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


omit [DecidableEq I]
variable {A B R : Mat I ℝ}

def Row (A : Mat I ℝ) := ∀ i, ∑ j, |A i j| ≤ 1

def Flat (A : Mat I ℝ) := Row A ∧ Row Aᵀ

theorem Row.mul (h : Row A) (k : Row B) : Row (A*B) := by
  intro i
  simp only [Matrix.mul_apply]
  apply (sum_le_sum (fun j _ => abs_sum_le_sum_abs _ _)).trans
  simp only [abs_mul]
  rw [sum_comm]
  exact (sum_le_sum (fun j _ => by
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (abs_nonneg _) (k j))).trans (h i)

theorem Flat.mul (h : Flat A) (k : Flat B) : Flat (A*B) :=
  ⟨h.1.mul k.1,by rw [transpose_mul]; exact k.2.mul h.2⟩

theorem flat_s (x : X) (b : Bool) : Flat (s x b) := by
  have hb : Row (s x b) := by
    intro i
    have he := congrArg (fun T : M X => T i i) (s_sq x b)
    have hh (j : State X) : |s x b i j| = s x b i j * s x b j i := by
      rw [← Matrix.transpose_apply (s x b) i j,s_tr]
      simp only [s,slot_apply]
      split
      · cases b <;> cases i x <;> cases j x <;> norm_num [pauli,sign]
      simp
    simp only [hh]
    exact (show (s x b * s x b) i i = (1 : M X) i i from he).le.trans (by simp)
  exact ⟨hb,by rwa [s_tr]⟩

theorem Flat.cost (h : Flat A) (k : Square R) :
    ∑ i, ∑ j, |A i j| * |R i j| ≤ R.trace := by
  have h₁ (T : Mat I ℝ) (ht : Row T) :
      ∑ i, ∑ j, |T i j| * R i i ≤ R.trace := by
    refine sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (k.nn i) (ht i)
  have a := h₁ A h.1
  have b := h₁ _ h.2
  rw [sum_comm] at b
  simp only [transpose_apply] at b
  calc
    _ ≤ ∑ i, ∑ j, (|A i j| * R i i + |A i j| * R j j)/2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [← mul_add, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (k.entry i j) (abs_nonneg _)
    _ ≤ R.trace := by
      simp only [← Finset.sum_div,sum_add_distrib]
      linarith

theorem Flat.bound (h : Flat A) (k : Square R) (hr : 0 ≤ r)
    (hb : ∀ i j, |B i j| ≤ r * |A i j|) : |read R B| ≤ r * R.trace := by
  simp only [read,trace,diag_apply,Matrix.mul_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.cost k) hr)
  simp only [Finset.mul_sum]
  rw [sum_comm (f := fun x y => r * (|A x y| * |R x y|))]
  refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul,← Matrix.transpose_apply R i j,k.symm.eq,← mul_assoc,mul_comm |R i j|]
  exact mul_le_mul_of_nonneg_right (hb j i) (abs_nonneg _)

end Polar
end Half
