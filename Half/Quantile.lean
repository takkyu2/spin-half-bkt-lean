module

public import Half.MaskedLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite quantile estimate converts uniform superlevel bounds into an exponential moment. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY


namespace Polar

variable {I : Type}

theorem quantile (p V : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hv : ∀ i, 0 ≤ V i)
    (s : Finset I) (h : ∀ i ∈ s, (∑ j ∈ s with V i ≤ V j, p j) * V i ^ 2 ≤ 1) :
    ∑ i ∈ s, p i * V i ≤ 2 * Real.sqrt (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs|hs
    · simp [hs]
    obtain ⟨i,hi,hm⟩ := exists_min_image s V hs
    have k := ih (s.erase i) (erase_ssubset hi) (by
      intro j hj
      apply le_trans _ (h j (mem_of_mem_erase hj))
      exact mul_le_mul_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (erase_subset i s))
          (fun z _ _ => hp z)) (sq_nonneg _))
    have hx := h i hi
    rw [filter_true_of_mem hm] at hx
    let a := ∑ j ∈ s, p j
    let b := ∑ j ∈ s.erase i, p j
    have he : p i + b = a := add_sum_erase _ _ hi
    have hb : 0 ≤ b := sum_nonneg fun _ _ => hp _
    have ha : b ≤ a := by linarith [hp i]
    have hz := Real.sqrt_le_sqrt ha
    have hvv : Real.sqrt a * V i ≤ 1 := by
      have ht : (Real.sqrt a * V i)^2 ≤ 1 := by
        rw [mul_pow,Real.sq_sqrt (hb.trans ha)]; exact hx
      nlinarith
    have ht : p i * V i ≤ 2 * (Real.sqrt a - Real.sqrt b) := by
      calc
        _ = (Real.sqrt a - Real.sqrt b) * ((Real.sqrt a + Real.sqrt b) * V i) := by
          rw [← mul_assoc,mul_comm (_ - _) (_ + _),← sq_sub_sq,Real.sq_sqrt (hb.trans ha),Real.sq_sqrt hb,← he,
            add_sub_cancel_right]
        _ ≤ _ := by
          rw [mul_comm 2]
          apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hz)
          nlinarith [mul_le_mul_of_nonneg_right hz (hv i)]
    rw [← add_sum_erase s (fun j => p j * V j) hi]
    change _ ≤ 2 * Real.sqrt a
    change _ ≤ 2 * Real.sqrt b at k
    linarith

end Polar
end Half
