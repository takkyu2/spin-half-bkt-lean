module

public import Half.Climb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Powers of two, divisibility and the last scale below a given length. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet

open Matrix NormedSpace Polar
open scoped Matrix

variable {n p k a m l : ℕ} {r : ℝ}

open Clock (Ribbon TM Web price bill hRoll vRoll)

open Modes hiding R

variable [NeZero a] [NeZero m] [NeZero l]

set_option synthInstance.maxSize 512

variable {U : Type} [Fintype U] [Nonempty U] {w q j : ℕ} [NeZero w] [NeZero q] [NeZero j]

open Form Cylinder

variable (hr : Ready r a) (g : a*l ≤ side p) {c d t : ℝ}


def Dyad (n : ℕ) := ∃ i : ℕ, n = 2^i

variable {x y z : ℕ}

namespace Dyad

theorem pos (hx : Dyad x) : 0 < x := by obtain ⟨i,rfl⟩ := hx; positivity

theorem real (hx : Dyad x) : 0 < (x:ℝ) := Nat.cast_pos.mpr hx.pos

theorem one : Dyad 1 := ⟨0,rfl⟩

theorem two : Dyad 2 := ⟨1,rfl⟩

theorem power (k : ℕ) : Dyad (2^k) := ⟨k,rfl⟩

theorem sized (h : Sized r x) : Dyad x := by
  obtain ⟨t,he⟩ := h.1
  exact ⟨360+t,he.trans (pow_add ..).symm⟩

theorem pow (hx : Dyad x) (n : ℕ) : Dyad (x^n) := by
  obtain ⟨i,rfl⟩ := hx
  exact ⟨i*n,(pow_mul ..).symm⟩

theorem mul (hx : Dyad x) (hy : Dyad y) : Dyad (x*y) := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact ⟨i+j,(pow_add ..).symm⟩

theorem part (hx : Dyad x) (hy : Dyad y) (h : x ≤ y) : ∃ i : ℕ, y = x*2^i := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  have hh := (pow_le_pow_iff_right₀ (show (1:ℕ) < 2 by decide)).mp h
  exact ⟨j-i,by rw [← pow_add,Nat.add_sub_of_le hh]⟩

theorem even (hx : Dyad x) (h : 2 ≤ x) : Even x := by
  obtain ⟨i,he⟩ := two.part hx h
  rw [he]
  exact even_two_mul _

theorem lower (hy : x ≤ y) (hx : 0 < x) :
    ∃ z, Dyad z ∧ x*z ≤ y ∧ y < 2*(x*z) := by
  have he : ∃ i : ℕ, y < x*2^i := by
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt y (show (1:ℕ)<2 by decide)
    exact ⟨i,hi.trans_le (Nat.le_mul_of_pos_left _ hx)⟩
  have ht := Nat.find_spec he
  cases hh : Nat.find he with
  | zero => rw [hh,pow_zero,mul_one] at ht; omega
  | succ i =>
    rw [hh,pow_succ] at ht
    exact ⟨2^i,power i,le_of_not_gt (Nat.find_min he (show i < Nat.find he by omega)),
      ht.trans_eq (by ring)⟩

end Dyad

end Sheet
end Half
