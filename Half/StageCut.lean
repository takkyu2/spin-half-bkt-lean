module

public import Half.Stage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! All required strip periods divide the same width. Terminal vortices then cost at least one full inverse temperature. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


open Phase
variable {m l a K k n j r s t : ℕ} {x y z : P} {b c : Bool}


variable [NeZero a] [NeZero m] [NeZero l] {w v : ℕ} [NeZero w] [NeZero v]

set_option synthInstance.maxSize 512


set_option exponentiation.threshold 5000

variable {ρ C D B : ℝ} {hr : Ready ρ a}


variable {ι : Type} [Fintype ι] {f : ι → Sites m l} {i u : Sites m l}


open Scene (reach)
variable {p : ℕ} {q : ℝ}


variable {M : ℕ}


namespace Stage

variable (H : Stage ρ a n m l p)
include H

omit [NeZero a] [NeZero l] in
theorem blocks : ∃ j : ℕ, 0 < j ∧ m = 4*(4*j) := by
  obtain ⟨t,ht⟩ := H.split
  have hm := NeZero.pos m
  refine ⟨gapSize n*t,?_,?_⟩
  · rw [mul_assoc] at ht; omega
  rw [ht]; ring

omit [NeZero a] [NeZero l] [NeZero w] in
theorem strips (hd : Dyad w) (hw : w ≤ widthAt n) :
    ∃ j : ℕ, 0 < j ∧ m = w*2*(2*j) := by
  obtain ⟨t,ht⟩ := H.split
  obtain ⟨i,hi⟩ := hd.part (width_dyad n) hw
  have hh : m = w*2*(2*(2*2^i*t)) := by
    rw [ht,show w*2*(2*(2*2^i*t)) = 8*(w*2^i)*t by ring,← hi,widthAt]
    ring
  refine ⟨_,?_,hh⟩
  by_contra! h
  have hm := NeZero.pos m
  rw [Nat.eq_zero_of_le_zero h,mul_zero,mul_zero] at hh; omega

omit [NeZero a] [NeZero l] in
theorem layers (h : k ≤ n) : ∃ j : ℕ, 0 < j ∧ m = span k*2*(2*j) := by
  apply H.strips (span_dyad k)
  have hl : tier k^5 ≤ gapSize n := by
    refine le_trans (Nat.pow_le_pow_right (tier_pos _).le (show 5 ≤ 8 by decide)) ?_
    unfold gapSize tier; gcongr
  have := (span_le k).trans hl
  unfold widthAt
  omega

theorem breaks (hr : Ready ρ a) (hc : cold ρ a) (hK : 2^n ≤ K) :
    (law hr H.fits m true (Label K)).chance (broken n) ≤ Real.exp (-ρ) := by
  obtain ⟨j,hj,he⟩ := H.strips (width_dyad n) le_rfl
  let : NeZero j := ⟨hj.ne'⟩
  apply le_trans (broken_bound (sparse hr hc hK) H.fits H.remote H.dl
    (by have := H.enough; omega) he H.volume)
  rw [Real.exp_le_exp,rate]
  linarith only [H.late,H.leakage hr.nn (NeZero.pos _) (NeZero.pos _),Box.cold_huge hc]

end Stage


end Vortex

end Sheet
end Half
