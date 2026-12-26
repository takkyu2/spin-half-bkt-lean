module

public import Half.RowBound
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Transposition past a blank region of arbitrary height. -/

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


theorem gap_limit (hr : 0 ≤ r) (n p j : ℕ) (hj : side n = 2*j) :
    Tendsto (fun k => Clock.size2 (bare p k r ^ j)) atTop (𝓝 (freeZ 0 (2*r) n p)) := by
  simpa only [Clock.size2,((bare_symm p _ r).pow j).eq,← pow_add,← two_mul,← hj]
    using! bare_limit hr n p

theorem window_cost (e : side p = side (dim a l) + j) (h : side n = 2*j)
    (σ : Equiv.Perm U) (f : Panel a U m l → ℝ)
    (hc : (prob hr m (l*2) U).Cost (twin σ f) c)
    (hd : c + rent r (dim a (l*2)) (dim a m) + rent r n (dim a m) ≤ 2*d) :
    (law hr g m false U).Cost f d := by
  have hp : 0 ≤ 2*r := by have := hr.nn; positivity
  apply of_ceiling hr.nn p (dim a m)
  rw [freeZ_swap]
  have hv := vertical_limit hr g e (Equiv.refl U) (fun z => Real.exp (f z))
  have ht := twin_limit hr σ f
  have hh := gap_limit hr.nn n (dim a m) j h
  have hs := le_of_tendsto_of_tendsto' (hv.pow 2) (ht.mul hh)
    (fun k => Clock.cs' (tested (dim a m) k r f) _)
  refine hs.trans ((mul_le_mul (to_ceiling hr.nn hc (dim a (l*2)) (dim a m)) (Cylinder.price hp n (dim a m))
    (freeZ_pos ..).le (mul_nonneg (Real.exp_pos _).le (pow_pos (bulk_pos hp _) _).le)).trans ?_)
  rw [ceiling,mul_mul_mul_comm,← Real.exp_add,← pow_add,
    show side (dim a (l*2)) + side n = side p * 2 by
      rw [e,h,dim_side hr.ge,dim_side hr.ge]; ring]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hd) (pow_pos (bulk_pos hp _) _).le

theorem rent_le (hr : 0 ≤ r) (n p : ℕ) :
    rent r n p ≤ 8*r*(side p)/side n := by
  have ht : (Real.pi/2)^2 ≤ 4 := by nlinarith [Real.pi_lt_four,Real.pi_pos]
  unfold rent Cylinder.tax
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by nlinarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

include hr in
theorem unit_rent (l w j : ℕ) [NeZero l] [NeZero w] [NeZero j] :
    rent r (dim a l) (dim a (w*j)) ≤ j * (8*r*w/l) := by
  refine (rent_le hr.nn _ _).trans_eq ?_
  rw [dim_side hr.ge,dim_side hr.ge]
  push_cast
  have ha : 0 < (a:ℝ) := Nat.cast_pos.mpr (NeZero.pos a)
  have hl : 0 < (l:ℝ) := Nat.cast_pos.mpr (NeZero.pos l)
  field_simp

end Sheet
end Half
