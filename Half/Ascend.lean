module

public import Half.Nested
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Summing the dyadic errors by a potential for the scale. -/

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


def reserve (r s t : ℝ) := 1/125 - 640*(1/s - 1/t + 2*t/r)

theorem reserve_step (r s t : ℝ) :
    reserve r s (t*2) = reserve r s t - 640 * spanLoss r (t*2) := by
  unfold reserve spanLoss
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

theorem Family.ascend (l : ℕ) (h : n = a*2^l)
    (hh : Family T J r D) (hd : Available (exchange (links T)) r D ρ)
    (hbase : (Fintype.card (U × G (2^l)):ℝ) / 125 ≤ orderSq (refineBy h J) ρ) :
    Fintype.card U * reserve r a n ≤ orderSq J ρ := by
  induction l generalizing n U with
  | zero =>
    have he : n = a := by simpa using h
    subst a
    rw [order_id,Fintype.card_prod,Modes.card] at hbase
    norm_num at hbase
    refine le_trans ?_ hbase
    have hr := hh.rp
    unfold reserve
    have hz : 0 ≤ (Fintype.card U:ℝ) * (2*n/r) := by positivity
    linarith
  | succ l ih =>
    let p := a*2^l
    have hp : n = p*2 := by unfold p; rw [h,pow_succ,mul_assoc]
    have hb : (Fintype.card ((U × G 2) × G (2^l)):ℝ) / 125 ≤
        orderSq (refineBy (show p = a*2^l from rfl) (refineBy hp J)) ρ := by
      have hf : n = a*(2^l*2) := by rw [← pow_succ]; exact h
      rw [order_comp hp (rfl : p = a*2^l) hf]
      change (Fintype.card (U × G (2^l*2)) : ℝ) / 125 ≤ orderSq (refineBy hf J) ρ at hbase
      simp only [Fintype.card_prod,ZMod.card,Nat.cast_mul] at hbase ⊢
      convert hbase using 1
      ring
    have hx := ih (rfl : p = a*2^l) (hh.refine hp) hb
    rw [Fintype.card_prod,Modes.card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hx
    have ht := hh.step hd hp
    rw [show (n:ℝ) = p*2 by exact_mod_cast hp] at ht ⊢
    rw [reserve_step]
    linarith only [ht,hx]

theorem reserve_bound {s t : ℝ} (hr : 0 < r) (hs : 10^8 ≤ s) (ht : 0 < t)
    (hu : 10^8 * t ≤ r) : 1/150 ≤ reserve r s t := by
  have he : 1/s ≤ 1/(10:ℝ)^8 := one_div_le_one_div_of_le (by norm_num) hs
  have hh : t/r ≤ 1/(10:ℝ)^8 := by rw [div_le_iff₀ hr]; linarith
  unfold reserve
  rw [mul_div_assoc]
  linarith [show 0 < 1/t by positivity]

end Polar
end Half
