module

public import Half.Span
public import Half.Quarter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cost of a single dyadic enlargement, summed over all designated parents. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY hiding step

namespace Polar

open Matrix NormedSpace
open scoped Matrix

variable {X Y E I : Type} [Fintype X] [DecidableEq X] [Fintype Y]
  [Fintype E] [Fintype I] [DecidableEq I] {n p : ℕ} {b r : ℝ}

variable {U : Type} [Fintype U]

open Modes

variable [NeZero n] {T : Mesh X} {j : G n ↪ X} {ρ : M X} {K : ℕ}

variable {a m l : ℕ} [NeZero a] [NeZero m] [NeZero l] [NeZero p]

variable {J : U → G n ↪ X} {D : ℝ}


theorem contrast_variance (h : n = a*2) (j : G n ↪ X) (ρ : M X) :
    ∑ z : G 2, magAxis (sub h j z) ρ =
      4 * magAxis j ρ + 16 * ∑ z, meanSquare ρ (put j (contrast h z)) := by
  unfold magAxis meanSquare
  simp only [← avg_sum,← avg_mul,← avg_add]
  congr 1
  funext i
  simp only [contrast_test,div_pow,sub_sq,← Finset.sum_div,sum_add_distrib,sum_sub_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,four_magnet,sum_const,card_univ,Modes.card,nsmul_eq_mul]
  push_cast
  ring

theorem Family.axis_step (hh : Family T J r D) (hd : Available (exchange (links T)) r D ρ)
    (h : n = a*2) :
    ∑ u, ∑ z : G 2, magAxis (sub h (J u) z) ρ ≤
      4 * ∑ u, magAxis (J u) ρ + 1280 * spanLoss r n * Fintype.card U := by
  have he (z : G 2) : ∑ u, meanSquare ρ (put (J u) (contrast h z)) ≤
      20 * spanLoss r n * Fintype.card U := by
    refine hh.spread hd (fun _ => contrast_size h z) (fun _ => contrast_total h z) ?_
    intro u i
    rw [contrast_test,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    have ht := (abs_sub ..).trans (add_le_add (magnet_abs (sub h (J u) z) i)
      (magnet_abs (J u) i))
    linarith
  simp only [contrast_variance,sum_add_distrib,← Finset.mul_sum]
  rw [sum_comm]
  have hx := sum_le_sum (s := univ) fun z _ => he z
  rw [sum_const,card_univ,Modes.card,nsmul_eq_mul] at hx
  norm_num at hx
  linarith only [hx]

theorem Family.step (hh : Family T J r D) (hd : Available (exchange (links T)) r D ρ)
    (h : n = a*2) :
    orderSq (refineBy h J) ρ ≤ 4 * (orderSq J ρ + 640 * spanLoss r n * Fintype.card U) := by
  rw [orderSq,Fintype.sum_prod_type]
  unfold orderSq mag refineBy
  simp only [sum_add_distrib]
  linarith only [hh.axis_step hd h,hh.axis_step hd.turnState h]

theorem Family.refine (hh : Family T J r D) (h : n = a*m) :
    Family T (refineBy h J) r D := by
  refine ⟨hh.regular,hh.gauss,hh.rp,fun z => (hh.squares z.1).sub h z.2,
    hh.disjoint.sub h,hh.fee.trans (le_of_eq ?_)⟩
  rw [Fintype.card_prod,Modes.card,Nat.cast_mul,Nat.cast_pow,show (n:ℝ)=a*m by exact_mod_cast h]
  ring

end Polar
end Half
