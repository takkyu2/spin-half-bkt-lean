module

public import Half.RareMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Exponential Chebyshev, finite union bounds and uniform estimates for a finite list of labels. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Mass

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J] {C c d : ℝ}
  {P : Mass Ω} {X : I → Ω → ℝ} {v : I → ℝ}


theorem Cost.markov {Y : Ω → ℝ} {A : Ω → Prop} {a c : ℝ} (h : P.Cost Y c)
    (he : ∀ z, A z → a ≤ Y z) :
    P.chance A ≤ Real.exp (c-a) := by
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),chance,avg,sum_mul]
  refine le_trans ?_ h
  apply sum_le_sum
  intro z _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (P.nn z)
  by_cases hz : A z
  · rw [bit_yes hz,one_mul]; exact Real.exp_le_exp.mpr (he _ hz)
  rw [bit_no hz,zero_mul]; exact (Real.exp_pos _).le

theorem chance_one (P : Mass Ω) (A : Ω → Prop) : P.chance A ≤ 1 :=
  le_trans (sum_le_sum fun z _ => mul_le_of_le_one_right (P.nn z) (bit_le _)) P.total

theorem cover (P : Mass Ω) (A : Ω → Prop) (B : I → Ω → Prop)
    (h : ∀ z, A z → ∃ i, B i z) :
    P.chance A ≤ ∑ i, P.chance (B i) := by
  unfold chance avg
  rw [sum_comm]
  refine sum_le_sum fun z _ => ?_
  dsimp only
  have hn (i : I) := mul_nonneg (P.nn z) (bit_nn (B i z))
  by_cases hz : A z
  · obtain ⟨i,hi⟩ := h z hz
    refine le_trans ?_ (single_le_sum (f:=fun i => P.val z * bit (B i z))
      (fun _ _ => hn _) (mem_univ i))
    rw [bit_yes hz,bit_yes hi]
  rw [bit_no hz,mul_zero]
  exact sum_nonneg fun _ _ => hn _

theorem union_bound (P : Mass Ω) (A : Ω → Prop) (B : I → Ω → Prop)
    (h : ∀ z, A z → ∃ i, B i z) {b c : ℝ}
    (hu : ∀ i, P.chance (B i) ≤ Real.exp c)
    (hc : (Fintype.card I:ℝ) ≤ Real.exp b) : P.chance A ≤ Real.exp (b+c) := by
  refine (P.cover A B h).trans ((sum_le_sum fun i _ => hu i).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,Real.exp_add]
  exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le


end Mass
end Half
