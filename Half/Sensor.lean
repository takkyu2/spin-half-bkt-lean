module

public import Half.CrossRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Local observables on edge rows of a strip. -/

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


def Inside (w q : ℕ) [NeZero q] (y : ZMod q) := w ≤ y.val ∧ y.val + w < q

/-- The two reflections are those on undirected tiles. A horizontal measurement
is odd in the horizontal mirror and even in the vertical one. -/
structure Sensor (a w : ℕ) [NeZero a] [NeZero w] (U : Type) where
  left : Equiv.Perm U
  top : Equiv.Perm U
  commute : Function.Commute left.symm top.symm
  read : ∀ {l : ℕ} [NeZero l], ZMod l → Panel a U w l → ℝ
  skew : ∀ {l : ℕ} [NeZero l] y (z : Panel a U w l), read y (mirror left z) = -read y z
  even : ∀ {l : ℕ} [NeZero l] y (z : Panel a U w l), read y (up top z) = read (rev y) z
  slide : ∀ {l : ℕ} [NeZero l] i y (z : Panel a U w l), read y (slideY i z) = read (y+i) z
  trim : ∀ {l q j : ℕ} [NeZero l] [NeZero q] [NeZero j] (h : l = q*j) i y
    (z : Panel a U w l), Inside w q y → read y (rowsAt h i z) = read (digits h (i,y)) z

def power {I : Type} [Fintype I] (v : I → ℝ) := ∑ i, v i ^ 2

def Capped {I : Type} (v : I → ℝ) (b : ℝ) := ∀ i, |v i| ≤ b

theorem power_nn {I : Type} [Fintype I] (v : I → ℝ) : 0 ≤ power v :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem power_zero {I : Type} [Fintype I] (v : I → ℝ) (h : power v = 0) (i : I) : v i = 0 := by
  have he : v i ^ 2 ≤ power v := single_le_sum (f := fun i => v i ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  nlinarith

theorem power_smul {I : Type} [Fintype I] (v : I → ℝ) (c : ℝ) :
    power (c • v) = c^2 * power v := by
  simp only [power,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

namespace Sensor
variable (A : Sensor a w U)

def total (v : ZMod l → ℝ) (z : Panel a U w l) := ∑ y, v y * A.read y z

omit [Fintype U] [Nonempty U] in
theorem scale (v : ZMod l → ℝ) (c : ℝ) :
    A.total (c • v) = c • A.total v := by
  funext z
  simp only [total,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem odd (v : ZMod l → ℝ) : (kit hr g w U).Odd (A.total v) := by
  apply kit_odd hr g A.left
  intro z
  simp only [total,A.skew,mul_neg,sum_neg_distrib]

omit [Fintype U] [Nonempty U] in
theorem shift (i : ZMod l) (v : ZMod l → ℝ) (z : Panel a U w l) :
    A.total v (slideY i z) = A.total (fun y => v (y-i)) z := by
  refine Fintype.sum_equiv (Equiv.addRight i) _ _ fun y => ?_
  change _ = v (y+i-i) * _
  rw [add_sub_cancel_right,A.slide]
  rfl

end Sensor

end Sheet
end Half
