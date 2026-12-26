module

public import Half.Border
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Axis exchange and translation on the measured torus. -/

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


theorem turn_law (σ : Equiv.Perm U) (z : Panel a U m l) :
    (prob hr m l U).val z = (prob hr l m U).val (turned σ z) := by
  simp only [prob,law,payment,weight,physical_swap r (wall (dim_side hr.ge m) (dim a l) _),
    wall_swap _ (dim_side hr.ge l) (dim_side hr.ge l).ge σ,extension_eq,
    freeZ_swap 0 (2*r) (dim a m) (dim a l),batch_swap l m a,mul_comm m l]

theorem turn_avg (σ : Equiv.Perm U) (f : Panel a U m l → ℝ) :
    (prob hr m l U).avg f = (prob hr l m U).avg (f ∘ (turned σ).symm) := by
  apply Fintype.sum_equiv (turned σ)
  intro z
  simp only [turn_law hr σ (m := m) (l := l),Function.comp_apply,Equiv.symm_apply_apply]

def slideX (i : ZMod m) : Equiv.Perm (Panel a U m l) :=
  (Equiv.addRight i).symm.arrowCongr (Equiv.refl _)

def slideY (i : ZMod l) : Equiv.Perm (Panel a U m l) :=
  (Equiv.refl _).arrowCongr ((Equiv.addRight i).symm.arrowCongr (Equiv.refl _))

omit [NeZero a] in
theorem trace_slide {D : Type} [Fintype D] [DecidableEq D] (i : ZMod m) (f : ZMod m → Mat D ℝ) :
    (chain (fun x => f (x+i))).trace = (chain f).trace := by
  rw [chain_trace,chain_trace]
  let e := (Equiv.addRight i).arrowCongr (Equiv.refl D)
  refine Fintype.sum_equiv e _ _ fun s => Fintype.prod_equiv (Equiv.addRight i) _ _ fun x => ?_
  rw [show Equiv.addRight i x - 1 = Equiv.addRight i (x-1) from show x+i-1=x-1+i by abel]
  simp only [e,Equiv.arrowCongr_apply,Function.comp_apply,Equiv.symm_apply_apply,Equiv.refl_apply]
  rfl

theorem slide_law (i : ZMod m) (z : Panel a U m l) :
    (law hr g m false U).val (slideX i z) = (law hr g m false U).val z := by
  have he := slab_limit hr.nn (dim_side hr.ge _) p false (slideX i z)
  have hj := slab_limit hr.nn (dim_side hr.ge _) p false z
  simp only [hol_zero,mul_one,slab] at he hj
  simp only [law]
  refine congrArg (· / _) (tendsto_nhds_unique ?_ hj)
  refine he.congr (fun k => ?_)
  exact trace_slide i (fun x => chip p k r (z x))

theorem slide_prob (i : ZMod l) (z : Panel a U m l) :
    (prob hr m l U).val (slideY i z) = (prob hr m l U).val z := by
  rw [turn_law hr (Equiv.refl U),turn_law hr (Equiv.refl U) z]
  exact slide_law hr (dim_side hr.ge m).ge i (turned (Equiv.refl U) z)

theorem cost_slide (i : ZMod l) (f : Panel a U m l → ℝ) (hc : (prob hr m l U).Cost f c) :
    (prob hr m l U).Cost (f ∘ slideY i) c := by
  rw [Mass.Cost,Mass.sumExp,Mass.avg,← Equiv.sum_comp (slideY i)] at hc
  simpa only [slide_prob,Mass.Cost,Mass.sumExp,Mass.avg,Function.comp_apply] using! hc

end Sheet
end Half
