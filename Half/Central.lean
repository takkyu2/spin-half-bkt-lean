module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A finite, rational bound on the lattice spin-wave sum. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half



namespace Modes

open scoped ComplexConjugate

variable {n K : ℕ} {x : ℝ}


def a (j : ℕ) : ℝ := Nat.centralBinom j / 4^j

theorem a_pos (j : ℕ) : 0 < a j := by
  have hj := Nat.centralBinom_pos j
  unfold a
  positivity

theorem rec_a (j : ℕ) : (j+1:ℝ) * a (j+1) = (j+1/2:ℝ) * a j := by
  have hh : (j+1:ℝ) * Nat.centralBinom (j+1) = 2*(2*j+1:ℝ)*Nat.centralBinom j := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ j
  rw [a,a,← mul_div_assoc,hh,pow_succ]
  ring

def term (j : ℕ) := a j * (a j ^2 + a (j+1)^2)
def rest (j : ℕ) := (4*j+3/2:ℝ)*a j ^ 3

theorem tail (j : ℕ) (h : 3 ≤ j) : term j + rest (j+1) ≤ rest j := by
  have he : a (j+1) = (j+1/2:ℝ) * a j / (j+1:ℝ) := by
    rw [eq_div_iff (by positivity),mul_comm,rec_a]
  unfold term rest
  rw [he,Nat.cast_add,Nat.cast_one]
  have hj : (3:ℝ) ≤ j := by exact_mod_cast h
  have ha := a_pos j
  field_simp
  nlinarith

theorem first_three : (∑ j ∈ range 3, term j) + rest 3 ≤ 39/20 := by
  norm_num [sum_range_succ,term,rest,a,Nat.centralBinom_eq_two_mul_choose,Nat.choose]

theorem series (K : ℕ) : ∑ j ∈ range K, term j ≤ 39/20 := by
  rcases le_total K 3 with h|h
  · refine (sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ =>
      mul_nonneg (a_pos i).le (by positivity))).trans ?_
    have ht : 0 ≤ rest 3 := by have := a_pos 3; unfold rest; positivity
    have := first_three
    unfold term at this
    linarith
  have he : (∑ j ∈ range K, term j) + rest K ≤ 39/20 := by
    induction K, h using Nat.le_induction with
    | base => exact first_three
    | succ j h ih =>
      rw [sum_range_succ]
      linarith [tail j h]
  have ht : 0 ≤ rest K := by have := a_pos K; unfold rest; positivity
  linarith

end Modes
end Half
