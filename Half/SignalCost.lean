module

public import Half.Ripple
public import Half.Shrink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Prices for nearest-neighbour tests at all heights. -/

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

variable {A : Sensor a 2 U} {F : Data a × U → Data a × U → ℝ}


set_option exponentiation.threshold 4096

abbrev firstHeight (a : ℕ) := a*2^114

def headroom (r : ℝ) := Real.sqrt (r/10^155)

def coefficient (r : ℝ) := 10^155/r

theorem headroom_sq (h : 0 ≤ r) : headroom r ^ 2 = r/10^155 :=
  Real.sq_sqrt (by positivity)

theorem Fine.short (ha : Fine A F) (hc : cold r a) :
    A.Short hr a (firstHeight a*2) (2*headroom r) (coefficient r/2) := by
  have hp := hc.pos
  have hn : 0 < (a:ℝ) := Nat.cast_pos.mpr (NeZero.pos a)
  have hl : (↑(firstHeight a*2:ℕ):ℝ) ≤ 10^27*r := by
    unfold firstHeight
    push_cast
    linarith [hc.2.2.1]
  have hd := ((Dyad.sized hc.2).mul (.power 114)).mul .two
  intro v hv
  let d := 10^107/r
  have hu : d * power v ≤ 1/10^12 := by
    have ht := hv.bound
    rw [mul_pow,headroom_sq hp.le] at ht
    unfold firstHeight at ht
    push_cast at ht
    unfold d
    field_simp
    apply le_of_mul_le_mul_left _ hn
    linarith [mul_pos hn hp]
  refine Kit.costs.mono (A.shrink hr v (d:=d) (by unfold d; positivity) ?_ hu)
    (mul_le_mul_of_nonneg_right ?_ (power_nn _))
  · intro u he
    have hh : power u ≤ r/(10^86*10^21) := by
      unfold d at he
      field_simp at he ⊢
      linarith
    exact (ha.charge hr hc hd hl u hh).mono (by norm_num)
  unfold d coefficient
  field_simp
  norm_num

theorem Fine.long (ha : Fine A F) (hc : cold r a) :
    A.Long hr a (firstHeight a) (headroom r) (2*coefficient r) := by
  have hp := hc.pos
  have hn : 0 < (a:ℝ) := Nat.cast_pos.mpr (NeZero.pos a)
  have hd : 0 < coefficient r := by unfold coefficient; positivity
  refine A.launch hr (by have := hr.ge; omega) (le_trans (by norm_num) (Box.cold_huge hc))
    ((Dyad.sized hc.2).mul (.power 114)) (Real.sqrt_nonneg _) hd ?_ le_rfl
    (y:=1/10^8) (by positivity) (by norm_num) (by linarith) ?_ (ha.short hr hc)
  · rw [headroom_sq hp.le,coefficient]
    field_simp
    norm_num
  unfold firstHeight
  push_cast
  field_simp
  linarith [hc.2.2.2]


end Sensor

end Sheet
end Half
