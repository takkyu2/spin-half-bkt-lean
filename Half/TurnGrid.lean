module

public import Half.Detect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Exchanging the two directions, also with a window of unmeasured rows. -/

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


theorem swap_engine (n p : ℕ) :
    renameMat (renameSites Bool (Equiv.prodComm (Coord n) (Coord p))) (exchange (gridNet n p)) =
      exchange (gridNet p n) := by
  simp only [exchange,map_sum,base,s,map_add,map_mul,rename_slot]
  refine Fintype.sum_equiv (swapEdge n p) _ _ ?_
  rintro ⟨⟨x,y⟩,b⟩
  cases b <;> rfl

theorem physical_swap (r : ℝ) (A : Rect n p → Q) :
    physical r false A = physical r false (A ∘ Prod.swap) := by
  let e := Equiv.prodComm (Coord n) (Coord p)
  rw [physical,physical,ordinary,ordinary,← rename_trace (renameSites Bool e),map_mul,rename_exp,
    map_smul,swap_engine,rename_tensor e (A := A) (B := A ∘ Prod.swap) (fun _ => rfl)]

def turned (σ : Equiv.Perm U) : Panel a U m l ≃ Panel a U l m :=
  let e := (permute (Equiv.prodComm _ _)).prodCongr σ
  ⟨fun z y x => e (z x y),fun z x y => e.symm (z y x),
    fun z => by funext x y; simp,fun z => by funext x y; simp⟩

def extension (p : ℕ) (A : Rect n q → Q) (x : Rect p q) :=
  if x.1.val < side n then A (x.1.val,x.2) else 1

omit [Fintype U] [Nonempty U] [NeZero q] in
theorem wall_swap (h : side n = a*m) (e : side q = a*l) (hg : a*l ≤ side p)
    (σ : Equiv.Perm U) (z : Panel a U m l) :
    wall h p (data z) ∘ Prod.swap = extension p (wall e n (data (turned σ z))) := by
  funext y
  obtain ⟨⟨i,u⟩,hi⟩ := (digits h).surjective y.2
  change wall h p (data z) (y.2,y.1) = _
  rw [extension,← hi]
  split
  · rename_i hy
    obtain ⟨⟨j,v⟩,hj⟩ := (digits e).surjective (y.1.val : Coord q)
    have hv := congrArg ZMod.val hj
    rw [ZMod.val_natCast_of_lt hy] at hv
    change (pack (side q) (j,v)).val = _ at hv
    rw [pack_val e] at hv
    have he : y.1 = place p (j,v) := ZMod.val_injective _ (hv.symm.trans (place_val hg _).symm)
    rw [← hj,he]
    have ht := wall_cell e h (data (turned σ z)) (j,i) (v,u)
    rw [cell_def] at ht
    rw [ht]
    simp only [wall,Equiv.symm_apply_apply,row,occupied (fits hg)]
    rfl
  rename_i hy
  have hh : y.1 ∉ Set.range (place (l := l) (a := a) p) := by
    rintro ⟨v,hv⟩
    apply hy
    rw [← hv,place_val hg,e]
    have ht := Nat.mul_le_mul_left a v.1.val_lt
    rw [Nat.mul_succ] at ht
    have := v.2.val_lt
    omega
  simp only [wall,Equiv.symm_apply_apply,row,vacant _ hh]

omit [NeZero q] in
theorem extension_eq (A : Rect q n → Q) : extension q A = A := by
  funext x
  simp [extension,ZMod.val_lt]

theorem batch_swap (m l : ℕ) [NeZero m] [NeZero l] (a : ℕ) [NeZero a] :
    batch a l ^ m = batch a m ^ l := by
  simp only [batch,Fintype.card_fun,ZMod.card,Nat.cast_pow,inv_pow,← pow_mul,mul_comm l m]

end Sheet
end Half
