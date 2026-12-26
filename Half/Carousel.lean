module

public import Half.UniformWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Moving the seam through an arbitrary initial segment of columns. -/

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

variable {s t' : ℕ} [NeZero s] [NeZero t']


def adjust (a : ℕ) [NeZero a] (u : Bool) (σ : Equiv.Perm U) :=
  if u then spinTile a σ else Equiv.refl (Tile a U)

def travel (d : Bool) (σ : Equiv.Perm U) (u : ZMod m) : Equiv.Perm (Panel a U m l) :=
  (slideX u).trans (Equiv.piCongrRight fun x =>
    (Equiv.refl _).arrowCongr (if x.val+u.val < m then Equiv.refl _ else adjust a d σ))

omit [Fintype U] [Nonempty U] [NeZero l] [NeZero m] in
theorem travel_at (d : Bool) (σ : Equiv.Perm U) (u : ZMod m) (z : Panel a U m l)
    (x : ZMod m) (y : ZMod l) :
    travel d σ u z x y = if x.val+u.val < m then z (x+u) y else adjust a d σ (z (x+u) y) := by
  change (if x.val+u.val < m then Equiv.refl _ else adjust a d σ) (z (x+u) y) = _
  split <;> rfl

omit [Nonempty U] in
theorem traveling (d : Bool) (σ : Equiv.Perm U) (u : ZMod m) (z : Panel a U m l) :
    (slab p k r (travel d σ u z) * hol p k d).trace = (slab p k r z * hol p k d).trace := by
  by_cases hu : u.val = 0
  · have he : travel d σ u z = z := by
      funext x y
      have hz := ZMod.natCast_zmod_val u
      rw [hu,Nat.cast_zero] at hz
      rw [travel_at,hu,add_zero,ite_eq_left x.val_lt,← hz,add_zero]
    rw [he]
  let s := m-u.val
  have ht := u.val_lt
  have hh : m = u.val+s := by unfold s; omega
  have hi : m = s+u.val := by omega
  have : NeZero s := ⟨by omega⟩
  have : NeZero u.val := ⟨hu⟩
  have hl (x : ZMod s) :
      travel d σ u z x.val = z ↑(u.val+x.val) := by
    funext y
    have hx := x.val_lt
    rw [travel_at,ZMod.val_natCast_of_lt (by omega : x.val < m),ite_eq_left (by omega),
      Nat.cast_add,ZMod.natCast_zmod_val u,add_comm]
  have hv (x : ZMod u.val) :
      travel d σ u z ↑(s+x.val) = fun y => adjust a d σ (z x.val y) := by
    funext y
    have hx := x.val_lt
    have he : (↑(s+x.val):ZMod m) + u = x.val := by
      conv => lhs; rhs; rw [← ZMod.natCast_zmod_val u]
      rw [← Nat.cast_add,
        show s+x.val+u.val = m+x.val by omega,Nat.cast_add,ZMod.natCast_self,zero_add]
    rw [travel_at,ZMod.val_natCast_of_lt (by omega : s+x.val < m),ite_eq_right (by omega),he]
  let A : Panel a U u.val l := fun x => z x.val
  have he : slab p k r (fun x : ZMod u.val => fun y => adjust a d σ (z x.val y)) *
      hol p k d = hol p k d * slab p k r A := by
    cases d
    · simp only [adjust,Bool.false_eq_true,ite_false,Equiv.refl_apply,hol_zero,mul_one,one_mul]; rfl
    exact (slab_spin p k r σ A).symm
  rw [slab,slab,append hi,append hh (fun x => chip p k r (z x))]
  simp only [hl,hv]
  unfold slab at he
  rw [mul_assoc,he,← mul_assoc,trace_mul_comm,← mul_assoc]

theorem travel_law (d : Bool) (σ : Equiv.Perm U) (u : ZMod m) (z : Panel a U m l) :
    (law hr g m d U).val (travel d σ u z) = (law hr g m d U).val z := by
  have he := slab_limit hr.nn (dim_side hr.ge _) p d (travel d σ u z)
  have hj := slab_limit hr.nn (dim_side hr.ge _) p d z
  simp only [law]
  exact congrArg (· / _) (tendsto_nhds_unique (he.congr (fun _ => traveling d σ u z)) hj)

theorem travel_cost (d : Bool) (σ : Equiv.Perm U) (u : ZMod m) (f : Panel a U m l → ℝ)
    (h : (law hr g m d U).Cost f c) :
    (law hr g m d U).Cost (f ∘ travel d σ u) c := by
  rw [Mass.Cost,Mass.sumExp,Mass.avg,← Equiv.sum_comp (travel d σ u)] at h
  simpa only [travel_law,Mass.Cost,Mass.sumExp,Mass.avg,Function.comp_apply] using! h

end Sheet
end Half
