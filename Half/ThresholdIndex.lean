module

public import Half.Aligned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Selecting the last admissible dyadic level by the physical width. At fixed temperature the level tends to infinity. -/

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


variable {X P' N : ℕ}

abbrev threshold (a n : ℕ) := a*(scale a n)^1024

omit [NeZero a] in
theorem threshold_mono (a : ℕ) (h : k ≤ n) : threshold a k ≤ threshold a n := by
  unfold threshold scale tier
  gcongr

theorem level_lt (a n : ℕ) [NeZero a] : n < threshold a n := by
  have he : n < tier n := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide) (by omega))
  exact (he.trans_le (cover_scale _ _)).trans_le ((le_self_pow₀
    ((tier_pos n).le.trans (cover_scale a n)) (by decide : 1024 ≠ 0)).trans
      (Nat.le_mul_of_pos_left _ (NeZero.pos a)))

theorem choose_level (h : threshold a k ≤ X) :
    ∃ n, k ≤ n ∧ threshold a n ≤ X ∧ X < threshold a (n+1) := by
  have he : ∃ i, X < threshold a i := ⟨X,level_lt a X⟩
  have hw := Nat.find_spec he
  have hu : k < Nat.find he := by
    by_contra! ht
    exact hw.not_ge ((threshold_mono a ht).trans h)
  exact ⟨Nat.find he-1,by omega,le_of_not_gt (Nat.find_min he (by omega : Nat.find he-1 < Nat.find he)),
    by rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find he)]⟩

theorem threshold_room (a n : ℕ) [NeZero a] :
    64 * anchor a n ≤ (scale a n)^1024 := by
  have hs : 64 ≤ scale a n := (by norm_num : 64 ≤ 10^6).trans
    ((tier_large n).trans (cover_scale a n))
  refine (Nat.mul_le_mul_right _ hs).trans ?_
  rw [anchor,← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem gap_budget (a n : ℕ) [NeZero a] :
    32*n*gapSize n ≤ anchor a n := by
  have ht : 32 ≤ tier n := (by norm_num : 32 ≤ 10^6).trans (tier_large n)
  have hn : n ≤ tier n := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul ht hn)).trans ?_
  rw [gapSize,← sq,← pow_add]
  exact mesh_anchor a n


end Vortex

end Sheet
end Half
