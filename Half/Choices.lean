module

public import Half.Late
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Entropy bounds for choices of displacements, signs and subsets of scales. -/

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


open Real

theorem two_exp (n : ℕ) : (2:ℝ)^n ≤ exp (n:ℝ) := by
  have ht : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  simpa only [mul_one] using (pow_le_pow_left₀ (by norm_num) ht n).trans_eq (exp_nat_mul 1 n).symm

theorem disc_exp (h : Big n) (hr : r ≤ 10*2^n) :
    (Fintype.card (↥(disc r)):ℝ) ≤ exp (20*n) := by
  rw [Fintype.card_coe,disc_size]
  have hn : (2*r+1)^2 ≤ (2:ℕ)^(20*n) := by
    have hs : 2*r+1 ≤ 2^(n+5) := by
      have he : 0 < (2:ℕ)^n := by positivity
      rw [pow_add]; omega
    refine (Nat.pow_le_pow_left hs 2).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold Big at h; omega)
  have ht := two_exp (20*n)
  push_cast at ht
  exact le_trans (by exact_mod_cast hn) ht

abbrev Count := 10^7
abbrev Picks (n : ℕ) := Fin Count → ↥(disc (10*2^n))

theorem picks_exp (h : Big n) :
    (Fintype.card (Picks n):ℝ) ≤ exp (10^7*(20*n)) := by
  unfold Picks
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    show (10:ℝ)^7 = (Count:ℝ) by norm_num [Count],Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (disc_exp h le_rfl) _

abbrev Band (n : ℕ) := Fin (n/32)
abbrev Signs (n : ℕ) := Bool × (Band n → Bool)

theorem signs_exp (h : Big n) : (Fintype.card (Signs n):ℝ) ≤ exp (20*n) := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← pow_succ']
  push_cast
  refine (two_exp _).trans (exp_le_exp.mpr ?_)
  exact_mod_cast (show n/32+1 ≤ 20*n by unfold Big at h; omega)

theorem gap_separation (h₀ : Big n) :
    10*2^n + gapSize (lag n) + 10*2^n ≤ gapSize n := by
  have hg : lag n + 1 ≤ n ∨ n = 0 := by unfold lag; omega
  rcases hg with h|h
  · have hh : 2 * gapSize (lag n) ≤ gapSize n := by
      unfold gapSize tier
      rw [← pow_mul,← pow_succ',← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have := gap_room n
    omega
  exact False.elim (by unfold Big at h₀; omega)


end Vortex

end Sheet
end Half
