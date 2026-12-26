module

public import Half.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Dimensionless losses in one doubling of the vertical period. -/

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

namespace Sensor

variable (A : Sensor a w U)


variable {D H b x y f : ℝ}

def pay (D H y : ℝ) := D - 10^7*y*H

def room (b y : ℝ) := (1+y)*b

theorem survives (hy : y ≤ 1/10^6) (hf : 1-y/40 ≤ f) : 0 < f := by linarith

theorem room_step (hy : 0 ≤ y) (hy' : y ≤ 1/10^6) (hf : 1-y/40 ≤ f) (hb : 0 ≤ b) :
    room b (y*(9/10)) ≤ f * room b y := by
  unfold room
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hb
  nlinarith

theorem loss (hy : 0 ≤ y) (hy' : y ≤ 1/10^6) (hf : 1-y/40 ≤ f) :
    1 ≤ (1+y)*f^2 := by
  have he : 1-y/10 ≤ f^2 := by nlinarith [sq_nonneg (f-1)]
  nlinarith [mul_le_mul_of_nonneg_left he hy]

theorem pay_step (hy : 0 ≤ y) (hy' : y ≤ 1/10^6) (hf : 1-y/40 ≤ f)
    (hD : D ≤ H) (h₁ : 0 ≤ pay D H y) (hH : 0 ≤ H) :
    pay D H y / f^2 + 10^5*y*H ≤ pay D H (y*(9/10)) := by
  have he : 0 < f := survives hy' hf
  have hp : pay D H y / f^2 ≤ pay D H y * (1+y) :=
    (div_le_iff₀ (by positivity)).mpr (by
      rw [mul_assoc]
      exact le_mul_of_one_le_right h₁ (loss hy hy' hf))
  have hh : pay D H y ≤ H := (sub_le_self _ (by positivity : 0 ≤ 10^7*y*H)).trans hD
  apply le_trans (add_le_add hp le_rfl)
  have ht := mul_le_mul_of_nonneg_right hh hy
  unfold pay at *
  linarith only [ht,mul_nonneg hy hH]

theorem pay_le (hD : D ≤ H) (hy : 0 ≤ y) (hH : 0 ≤ H) :
    pay D H y ≤ H := (sub_le_self _ (by positivity : 0 ≤ 10^7*y*H)).trans hD

omit [NeZero w] in
theorem fee_survive (hr : 1 ≤ r) (hy : 0 ≤ y) (hy' : y ≤ 1/10^6)
    (hf : 8*r*w/q ≤ y^3) :
    1-y/40 ≤ lambda q w ∧ 2*w < q := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have ht : 2*w/(q:ℝ) ≤ y/40 := by
    have hs : 4 * (2*w/(q:ℝ)) ≤ y^3 := by
      rw [← mul_div_assoc]
      exact (div_le_div_of_nonneg_right (by nlinarith [(Nat.cast_nonneg (α:=ℝ) w)]) hq.le).trans hf
    have hz := pow_le_pow_left₀ hy hy' 2
    linarith [mul_le_mul_of_nonneg_right hz hy]
  refine ⟨sub_le_sub_left ht 1,?_⟩
  have hm : 2*(w:ℝ)/q < 1 := by linarith
  rw [div_lt_iff₀ hq,one_mul] at hm
  exact_mod_cast hm

end Sensor

end Sheet
end Half
