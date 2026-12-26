module

public import Half.ManyGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Regrouping disjoint tests, taking averages, and selecting signs. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Mass

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J] {C c d : ℝ}
  {P : Mass Ω} {X : I → Ω → ℝ} {v : I → ℝ}


theorem Linear.relax (h : P.Linear X C v) {w : I → ℝ} (he : ∀ i, v i ≤ w i) :
    P.Linear X C w := by
  refine ⟨fun i => (h.nn i).trans (he i), fun t => (h.price t).weaken ?_⟩
  gcongr with i
  exact he i

theorem Linear.array {K : Type} [Fintype K] {X : K → Ω → ℝ} {v : K → ℝ}
    (h : P.Linear X C v) (e : I × J ≃ K) (b : K → ℝ) :
    P.Linear (fun i z => ∑ j, b (e (i,j)) * X (e (i,j)) z) C
      (fun i => ∑ j, v (e (i,j)) * b (e (i,j))^2) := by
  refine ⟨fun i => sum_nonneg fun j _ => mul_nonneg (h.nn _) (sq_nonneg _),?_⟩
  intro t
  have ht := h.price fun k => t (e.symm k).1 * b k
  simp only [← Equiv.sum_comp e,Fintype.sum_prod_type,Equiv.symm_apply_apply] at ht
  simp only [Finset.mul_sum,Finset.sum_mul]
  simpa only [mul_pow,mul_assoc,mul_left_comm,mul_comm] using! ht

theorem Linear.absolute (h : P.Linear X C v) (d : ℝ) :
    P.Cost (fun z => ∑ i, d * |X i z|) (Fintype.card I + (C + ∑ i, v i * d^2)) := by
  let a (s : I → Bool) (i : I) := if s i then -d else d
  let F (s : I → Bool) := fun z => Real.exp (∑ i, a s i * X i z)
  have he (z) : Real.exp (∑ i, d * |X i z|) ≤ ∑ s : I → Bool, 1 * F s z := by
    let s : I → Bool := fun i => decide (X i z < 0)
    refine le_trans ?_ (single_le_sum (f:=fun s => 1*F s z)
      (fun _ _ => by unfold F; positivity) (mem_univ s))
    rw [one_mul]
    apply Real.exp_le_exp.mpr
    exact sum_le_sum fun i _ => by
      by_cases hi : X i z < 0
      · simp [a,s,hi,abs_of_neg hi]
      simp [a,s,hi,abs_of_nonneg (le_of_not_gt hi)]
  apply le_trans (P.avg_le he)
  rw [P.avg_sum (fun _ => 1) F,Real.exp_add]
  have hu (s) : P.avg (F s) ≤ Real.exp (C + ∑ i, v i * d^2) := by
    have ht : ∀ i, (a s i)^2 = d^2 := fun i => by unfold a; split <;> ring
    simpa only [Cost,sumExp,ht] using! h.price (a s)
  refine le_trans (sum_le_sum fun s _ => (one_mul _).le.trans (hu s)) ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,
    Nat.cast_ofNat,show (Fintype.card I:ℝ) = Fintype.card I * (1:ℝ) by ring,Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
    (by linarith [Real.add_one_le_exp 1]) _) (Real.exp_pos _).le

end Mass
end Half
