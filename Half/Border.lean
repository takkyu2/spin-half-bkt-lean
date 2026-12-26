module

public import Half.TurnGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Transposing a partially measured torus gives a power of the bare transfer. -/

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


omit [NeZero q] in
theorem border_chain (A : Rect q n → Q) (hh : side p = side q+j) (r : ℝ) (k : ℕ) :
    chain (fun x => col k r (fun y => extension p A (x,y))) =
    chain (fun x => col k r (fun y => A (x,y))) * bare n k r ^ j := by
  rw [append hh]
  have hl (x : Coord q) (y : Coord n) : extension p A (x.val,y) = A (x,y) := by
    have ht : x.val < side p := by have := x.val_lt; omega
    simp only [extension,ZMod.val_natCast_of_lt ht,x.val_lt,ite_true,ZMod.natCast_zmod_val]
  have hr' (x : ZMod j) (y : Coord n) : extension p A (↑(side q + x.val),y) = 1 := by
    have ht : side q + x.val < side p := by have := x.val_lt; omega
    simp only [extension,ZMod.val_natCast_of_lt ht,not_lt.mpr (Nat.le_add_right _ _),ite_false]
  simp only [hl,hr',plain]
  rfl

include hr in
omit [NeZero q] [Nonempty U] in
theorem vertical (h : side n = a*m) (e : side q = a*l) (hh : side p = side q+j)
    (σ : Equiv.Perm U) (z : Panel a U m l) :
    Tendsto (fun k => (slab n k r (turned σ z) * bare n k r ^ j).trace) atTop
      (𝓝 (payment r h p false z)) := by
  have he (k) : (slab n k r (turned σ z) * bare n k r ^ j).trace =
      lot U ^ (l*m) * (batch a m ^ l *
        approx r false (extension p (wall e n (data (turned σ z)))) k) := by
    rw [slab_eq,Matrix.smul_mul,trace_smul,smul_eq_mul,← cable hr.nn,hol_zero,mul_one,
      border_chain _ hh,chained e]
    simp only [ribbon,letter,chain_smul,prod_const,card_univ,ZMod.card,Matrix.smul_mul,
      trace_smul,smul_eq_mul,wall,Equiv.symm_apply_apply]
    rfl
  simp only [he,payment,weight,physical_swap r (wall h p _),wall_swap h e (by omega : a*l ≤ side p) σ,
    batch_swap l m a,mul_comm m l]
  exact ((physical_limit r false _).const_mul _).const_mul _

theorem vertical_limit (hh : side p = side (dim a l)+j)
    (σ : Equiv.Perm U) (f : Panel a U m l → ℝ) :
    Tendsto (fun k => ((op (dim a m) k r (f ∘ (turned σ).symm)) *
      bare (dim a m) k r ^ j).trace) atTop
      (𝓝 ((law hr g m false U).avg f * freeZ 0 (2*r) (dim a m) p)) := by
  rw [law_avg,div_mul_cancel₀ _ (freeZ_pos ..).ne']
  have he (k) : ((op (dim a m) k r (f ∘ (turned σ).symm)) *
      bare (dim a m) k r ^ j).trace =
      ∑ z, f z * (slab (dim a m) k r (turned σ z) * bare (dim a m) k r ^ j).trace := by
    rw [op_eq,Finset.sum_mul,trace_sum,← Equiv.sum_comp (turned σ)]
    simp only [Matrix.smul_mul,trace_smul,smul_eq_mul,Function.comp_apply,Equiv.symm_apply_apply]
  simp only [he,register]
  exact tendsto_finsetSum _ fun z _ =>
    (vertical hr (dim_side hr.ge m) (dim_side hr.ge l) hh σ z).const_mul _

end Sheet
end Half
