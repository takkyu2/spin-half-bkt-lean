module

public import Half.ModeGamma
public import Half.Convolve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Exact finite moments, with an explicit bound excluding aliases. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half



namespace Modes

open scoped ComplexConjugate

variable {n K : ℕ} {x : ℝ}

variable [NeZero n]


theorem expand (m : ℕ) (k : G n) : (4 * (γ k : ℂ)) ^ m =
    ∑ i ∈ range (m+1), ∑ j ∈ range (m+1),
      (m.choose i : ℂ) * m.choose j * χ k (index n m i j) := by
  rw [← factor,mul_pow,mul_pow,add_pow,add_pow]
  simp only [one_pow,mul_one,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [index,χ_add,χ_add,χ_nsmul,χ_nsmul,χ_nsmul]
  ring

theorem m_exp (j : ℕ) (hn : 2*(2*j) < n) :
    ∑ k : G n, (4 * (γ k : ℂ))^(2*j) = (Nat.centralBinom j : ℂ)^2 * (n:ℂ)^2 := by
  let m := 2*j
  have he (i : ℕ) (hi : i ∈ range (m+1)) (l : ℕ) (hl : l ∈ range (m+1)) :
      ∑ k : G n, (m.choose i : ℂ) * m.choose l * χ k (index n m i l) =
        if j = i then (if j = l then (Nat.centralBinom j : ℂ)^2*(n:ℂ)^2 else 0) else 0 := by
    rw [← Finset.mul_sum,orthogonal]
    simp only [index_zero (m := m) hn (Nat.le_of_lt_succ (mem_range.mp hi))
      (Nat.le_of_lt_succ (mem_range.mp hl))]
    unfold m
    simp only [show (i+l = 2*j ∧ i=l) ↔ (j=i ∧ j=l) by omega]
    by_cases h : j = i
    · subst i
      by_cases hl : j = l
      · subst l; simp [Nat.centralBinom_eq_two_mul_choose,sq]
      simp [hl]
    simp [h]
  simp only [expand]
  rw [sum_comm]
  have hj : j ∈ range (m+1) := mem_range.mpr (by unfold m; omega)
  change ∑ i ∈ range (m+1), ∑ k : G n, ∑ l ∈ range (m+1),
    (m.choose i : ℂ) * m.choose l * χ k (index n m i l) = _
  calc
    _ = ∑ i ∈ range (m+1), ∑ l ∈ range (m+1),
        if j = i then (if j = l then (Nat.centralBinom j : ℂ)^2*(n:ℂ)^2 else 0) else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [sum_comm]
      exact sum_congr rfl fun l hl => he i hi l hl
    _ = _ := by
      rw [sum_eq_single_of_mem j hj]
      · simp [hj]
      exact fun i _ hi => by simp [Ne.symm hi]

theorem moment (j : ℕ) (hn : 2*(2*j) < n) :
    ∑ k : G n, (γ k ^ 2)^j = a j ^2 * (n:ℝ)^2 := by
  have he : ∑ k : G n, (4 * γ k)^(2*j) = (Nat.centralBinom j : ℝ)^2 * (n:ℝ)^2 := by
    exact_mod_cast m_exp j hn
  simp only [mul_pow,← Finset.mul_sum] at he
  simp only [← pow_mul,a,div_pow]
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity),mul_comm,mul_comm j 2]
  exact he

end Modes
end Half
