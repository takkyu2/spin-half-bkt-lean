module

public import Half.Markov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! An avoidance bound by a finite family of measure-preserving bit flips. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Mass

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J] {C c d : ℝ}
  {P : Mass Ω} {X : I → Ω → ℝ} {v : I → ℝ}


theorem chance_union (P : Mass Ω) (A B D : Ω → Prop)
    (h : ∀ z, (A z ∨ B z → D z) ∧ ¬(A z ∧ B z)) :
    P.chance A + P.chance B ≤ P.chance D := by
  unfold chance avg
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (P.nn _)
  dsimp only
  have hh := h z
  unfold bit
  split_ifs <;> norm_num
  all_goals tauto

theorem chance_equiv (P : Mass Ω) (A : Ω → Prop) (e : Equiv.Perm Ω)
    (he : ∀ z, P.val z = P.val (e z)) :
    P.chance (fun z => A (e z)) = P.chance A := by
  exact Fintype.sum_equiv e _ _ fun z => congrArg (· * bit (A (e z))) (he z)

theorem avoid_step (P : Mass Ω) (A B : Ω → Prop) (hh : ∀ z, A z → B z)
    (T : Type) [Fintype T] (e : T → Equiv.Perm Ω) (hs : (Fintype.card T:ℝ) ≤ 256)
    (he : ∀ i z, P.val z = P.val (e i z))
    (h : ∀ z, B z → ∃ i, B (e i z) ∧ ¬ A (e i z)) :
    P.chance A ≤ Real.exp (-1/256)*P.chance B := by
  let D := fun z => B z ∧ ¬ A z
  have ht : P.chance B ≤ 256 * P.chance D := by
    apply le_trans (P.cover B (fun i z => D (e i z)) h)
    simp_rw [fun i => P.chance_equiv D (e i) (he i)]
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hs (P.chance_nn _)
  have hu : P.chance A + P.chance D ≤ P.chance B := by
    apply P.chance_union
    intro z; unfold D; specialize hh z; tauto
  linarith only [hu,ht,mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-1/256)) (P.chance_nn B)]

theorem avoid (P : Mass Ω) (A : I → Ω → Prop) (T : I → Type)
    [∀ i, Fintype (T i)] (e : ∀ i, T i → Equiv.Perm Ω)
    (hs : ∀ i, (Fintype.card (T i):ℝ) ≤ 256)
    (he : ∀ i j z, P.val z = P.val (e i j z))
    (h : ∀ i z, ∃ j, ¬A i (e i j z) ∧ ∀ k, k ≠ i → A k z → A k (e i j z)) :
    P.chance (fun z => ∀ i, A i z) ≤ Real.exp (-1/256*Fintype.card I) := by
  classical
  let G (s : Finset I) := fun z => ∀ i ∈ s, A i z
  have ht (s : Finset I) : P.chance (G s) ≤ Real.exp (-1/256*s.card) := by
    induction s using Finset.induction_on with
    | empty => simpa using P.chance_one (G ∅)
    | @insert i s hi ih =>
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm,Real.exp_add]
      refine le_trans (P.avoid_step _ (G s) (fun z hz k hk => hz k (mem_insert_of_mem hk))
        _ (e i) (hs i) (he i) ?_) (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)
      intro z hz
      obtain ⟨j,hj,hu⟩ := h i z
      exact ⟨j,fun k hk => hu k (by rintro rfl; contradiction) (hz k hk),
        fun hh => hj (hh i (mem_insert_self ..))⟩
  simpa only [G,mem_univ,forall_true_left,card_univ] using ht univ


end Mass
end Half
