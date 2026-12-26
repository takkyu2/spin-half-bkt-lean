module

public import Half.ScreenPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Simultaneous small-amplitude events have an exponential cost per selected cell. -/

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


variable {m₀ : X → Bool}

theorem suppression (hg : Four (links T)) (hk : Dom (links T) r)
    (hr : 2^3500 ≤ r) (hn : Sized r n) (hJ : Exclusive J) (hc : ∀ u, Chart T (J u))
    (hm : ∀ u, Balanced m₀ (J u)) :
    tilt (links T) r m₀ (damp r m₀ J) ≤ Real.exp (-(rate r * Fintype.card U)) := by
  have hp : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hl := hJ.lips hp hn m₀ (links T)
  have hf (i : State X) : damp r m₀ J i ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg (by unfold strengthAt; exact neg_nonpos.mpr (by positivity))
    unfold totalSq lengthSq; positivity
  cases isEmpty_or_nonempty U with
  | inl h =>
    simp [tilt,damp,totalSq,law_sum]
  | inr h =>
    by_contra! he
    have hd := tilted_available hp.le hl hf he.le
    have ht : Family T J r (r * price (surface (links T) r J) + rate r * Fintype.card U) :=
      ⟨hg,hk,hp,hc,hJ,small_fee hJ hg hp hn⟩
    have hu := ht.measured_size hd hr hn hm
    have hx := tilted_lower he.le
    rw [← mask_read,avg_read] at hx
    unfold damp at hx
    rw [avg_mul] at hx
    unfold rate strengthAt at hx
    unfold damp strengthAt at hu
    linarith only [hx,mul_le_mul_of_nonneg_left hu hp.le,
      show 0 < r * Fintype.card U by positivity]

theorem small_blocks (hg : Four (links T)) (hk : Dom (links T) r)
    (hr : 2^3500 ≤ r) (hn : Sized r n) (hJ : Exclusive J) (hc : ∀ u, Chart T (J u))
    (hm : ∀ u, Balanced m₀ (J u)) (s : Finset (State X))
    (hs : ∀ i ∈ s, ∀ u, lengthSq m₀ (J u) i ≤ 1/100000) :
    ∑ i ∈ s, law (links T) r m₀ i ≤ Real.exp (-(r/10^25) * Fintype.card U) := by
  have hp : 0 < r := lt_of_lt_of_le (by positivity) hr
  have ht := suppression hg hk hr hn hJ hc hm
  let R : ℝ := -(rate r * Fintype.card U) + (r/10^25) * Fintype.card U
  have hw : Real.exp (-(r/10^25) * Fintype.card U) * Real.exp R =
      Real.exp (-(rate r * Fintype.card U)) := by
    rw [← Real.exp_add]; congr 1; unfold R; ring
  apply (mul_le_mul_iff_left₀ (Real.exp_pos R)).mp
  rw [hw,Finset.sum_mul]
  apply le_trans _ ht
  unfold tilt
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun i _ _ => mul_nonneg (law_nn ..) (Real.exp_pos _).le))
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (law_nn ..)
  have he := sum_le_sum (s := univ) fun u _ => hs i hi u
  rw [sum_const,card_univ,nsmul_eq_mul] at he
  unfold damp strengthAt totalSq R rate
  linarith only [mul_le_mul_of_nonneg_left he hp.le,
    show 0 ≤ r * Fintype.card U by positivity]

end Polar
end Half
