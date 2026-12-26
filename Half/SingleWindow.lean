module

public import Half.Sweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! One insertion of an arbitrary pressure-controlled test in a box with a seam. -/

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


variable {s : ℕ} [NeZero s]

omit [NeZero l] [Nonempty U] [Fintype U] [NeZero q] in
theorem read_first (h : w = 2*q) (e : s = w*2) (b : m = s*(2*j))
    (d : Bool) (σ : Equiv.Perm U) (x : ZMod m) (z : Panel a U m l) :
    center h e (readSegments _ b (travel d σ x z) 0) = view w d σ x z := by
  funext i y
  have ht : q+i.val < s := by have := i.val_lt; omega
  rw [center,segments,digits_def,ZMod.val_zero,mul_zero,zero_add,
    ZMod.val_natCast_of_lt ht,view,show w/2=q by omega]

theorem single_window (h : w = 2*q) (e : s = w*2) (b : m = s*(2*j))
    (d : Bool) (σ : Equiv.Perm U) (x : ZMod m)
    (f : Panel a U w l → ℝ) (hc : (kit hr g w U).costs f c) :
    (law hr g m d U).Cost (fun z => f (view w d σ x z)) (c+leak r p a m) := by
  let F (i : ZMod (2*j)) := if i = 0 then f else fun _ => 0
  let C (i : ZMod (2*j)) : ℝ := if i = 0 then c else 0
  have ht (i) : (kit hr g w U).costs (F i) (C i) := by
    unfold F C
    split; exact hc; exact Form.Kit.costs.zero _
  have he := travel_cost hr g d σ x _ (mixed_word hr g h e b rfl d F C ht)
  refine he.mono (fun z => le_of_eq ?_) (by simp [C])
  rw [Function.comp_apply,bands,fabric,sum_eq_single_of_mem 0 (mem_univ _)
    (fun i _ hi => by simp [F,hi]),read_first]
  simp [F]


end Sheet
end Half
