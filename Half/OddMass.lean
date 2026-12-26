module

public import Half.Harmonics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The odd-displacement marginal has a definite sign and a finite total budget via the alternating mode. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

open scoped Matrix
open Cylinder

namespace Wave

variable {N l m i j u : ℕ} {q r : ℝ}


theorem odd_limit (hc : 0 ≤ c) (hn : side n = 2*m) (hi : i < m) (p : ℕ) :
    Tendsto (fun k => (side p : ℝ) * H p k c 1 i (m-1-i)) atTop
      (𝓝 (-marginal c p (↑(2*i+1:ℕ) : Coord n) * freeZ 0 c n p)) := by
  have h := raw_limit hc (show 1 ≤ 2*i+1 by omega) (by omega : 2*i+1 < side n) p
  simp only [Nat.add_sub_cancel,show side n-1-(2*i+1) = 2*(m-1-i) by omega,raw_even] at h
  exact h

theorem odd_nn (hc : 0 ≤ c) (hn : side n = 2*m) (hi : i < m) (p : ℕ) :
    0 ≤ -marginal c p (↑(2*i+1:ℕ) : Coord n) :=
  nonneg_of_mul_nonneg_left (ge_of_tendsto (odd_limit hc hn hi p)
    (Eventually.of_forall fun _ => mul_nonneg (side_pos p).le (H_nn ..))) (freeZ_pos ..)

theorem odd_le (hc : 0 ≤ c) (hn : side n = 2*m) (hi : i ≤ l) (hl : 2*l+1 ≤ m) (p : ℕ) :
    -marginal c p (↑(2*l+1:ℕ) : Coord n) ≤ -marginal c p (↑(2*i+1:ℕ) : Coord n) := by
  apply le_of_mul_le_mul_right _ (freeZ_pos 0 c n p)
  refine le_of_tendsto_of_tendsto' (odd_limit hc hn (by omega) p)
    (odd_limit hc hn (by omega) p) fun k => mul_le_mul_of_nonneg_left ?_ (side_pos _).le
  have he := raw_down c p k hi (by omega : i ≤ m-1-l)
  rwa [show l+(m-1-l)-i=m-1-i by omega] at he

theorem alternating (hc : 0 ≤ c) (hn : side n = 2*m) (p : ℕ) :
    2 * ∑ i ∈ range m, -marginal c p (↑(2*i+1:ℕ) : Coord n) ≤ c := by
  have h₀ : 0 ≤ pol c n p 0 :=
    div_nonneg (mul_nonneg (mode_nonneg hc _ _) (side_pos _).le) (side_pos _).le
  have he : pol c n p Real.pi - pol c n p 0 =
      2 * ∑ i ∈ range m, -marginal c p (↑(2*i+1:ℕ) : Coord n) := by
    rw [pol_range hc (pi_allowed hn),pol_range hc (show allowed n 0 by exact ⟨0,by simp⟩),
      ← sum_sub_distrib,congrArg range hn,pairs,Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h (j : ℕ) : cs Real.pi j = (-1)^j := by rw [cs,mul_comm,Real.cos_nat_mul_pi]
    simp only [part,h,pow_succ,pow_mul,show (-1:ℝ)^2=1 by norm_num,one_pow,
      show ∀ j, cs 0 j = 1 by simp [cs]]
    ring
  linarith only [h₀,he,bound hc n p Real.pi]

theorem odd_budget (hc : 0 ≤ c) (hn : side n = 2*m) (hl : 2*l+1 ≤ m) (p : ℕ) :
    (↑(l+1:ℕ) : ℝ) * -marginal c p (↑(2*l+1:ℕ) : Coord n) ≤ c := by
  have he := sum_le_sum (s:=range (l+1)) (fun i hi => odd_le hc hn (Nat.le_of_lt_succ
    (mem_range.mp hi)) hl p)
  rw [sum_const,card_range,nsmul_eq_mul] at he
  have ht := he.trans (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : l+1 ≤ m))
    (fun i hi _ => odd_nn hc hn (mem_range.mp hi) p))
  linarith only [ht,alternating hc hn p,hc]

end Wave

end Clock
end Half
