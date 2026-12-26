module

public import Half.Witness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Finite products of rare events, allowing one additive error for the whole box. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Mass

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J] {C c d : ℝ}
  {P : Mass Ω} {X : I → Ω → ℝ} {v : I → ℝ}


def bit (p : Prop) : ℝ := if p then 1 else 0

theorem bit_nn (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> norm_num

theorem bit_le (p : Prop) : bit p ≤ 1 := by unfold bit; split <;> norm_num

theorem bit_yes {p : Prop} (h : p) : bit p = 1 := ite_eq_left h

theorem bit_no {p : Prop} (h : ¬ p) : bit p = 0 := ite_eq_right h

def chance (P : Mass Ω) (A : Ω → Prop) := P.avg (fun z => bit (A z))

theorem chance_nn (P : Mass Ω) (A : Ω → Prop) : 0 ≤ P.chance A :=
  sum_nonneg fun _ _ => mul_nonneg (P.nn _) (bit_nn _)

theorem chance_le (P : Mass Ω) {A B : Ω → Prop} (h : ∀ z, A z → B z) :
    P.chance A ≤ P.chance B := by
  apply P.avg_le
  intro z
  by_cases hz : A z
  · rw [bit_yes (h z hz)]; exact bit_le _
  rw [bit_no hz]; exact bit_nn _

omit [Fintype I] in
theorem rare (P : Mass Ω) (A : I → Ω → Prop) (s : Finset I) (w : I → ℝ)
    (hc : ∀ t ⊆ s, P.chance (fun z => ∀ i ∈ t, A i z) ≤ Real.exp (C - d*t.card)) :
    P.Cost (fun z => ∑ i ∈ s, w i * bit (A i z)) (C + ∑ i ∈ s, Real.exp (w i - d)) := by
  let F (i : I) (z : Ω) := if A i z then Real.exp (w i) else 0
  have he (z) : Real.exp (∑ i ∈ s, w i * bit (A i z)) ≤
      ∑ t ∈ s.powerset, ∏ i ∈ t, F i z := by
    rw [Real.exp_sum,← prod_add_one]
    refine prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => ?_
    by_cases hi : A i z <;> simp [F,bit,hi]
  apply le_trans (P.avg_le he)
  rw [avg,Real.exp_add,Real.exp_sum]
  simp only [Finset.mul_sum]
  rw [sum_comm]
  have ht (t : Finset I) (hs : t ∈ s.powerset) :
      ∑ z, P.val z * (∏ i ∈ t, F i z) ≤
        Real.exp C * ∏ i ∈ t, Real.exp (w i-d) := by
    have heq : (∑ z, P.val z * (∏ i ∈ t, F i z)) =
        P.chance (fun z => ∀ i ∈ t, A i z) * (∏ i ∈ t, Real.exp (w i)) := by
      rw [chance,avg,Finset.sum_mul]
      exact sum_congr rfl fun z _ => by
        unfold F
        rw [prod_ite_zero,bit]
        split <;> simp
    rw [heq]
    refine (mul_le_mul_of_nonneg_right (hc _ (mem_powerset.mp hs))
      (prod_nonneg fun _ _ => (Real.exp_pos _).le)).trans_eq ?_
    rw [← Real.exp_sum,← Real.exp_sum,← Real.exp_add,← Real.exp_add,
      sum_sub_distrib,sum_const,nsmul_eq_mul]
    ring_nf
  apply le_trans (sum_le_sum ht)
  rw [← Finset.mul_sum,← prod_add_one]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => Real.add_one_le_exp _

end Mass
end Half
