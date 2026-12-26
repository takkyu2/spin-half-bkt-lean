module

public import Half.Planar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Putting the two sides of a reflection on two tensor factors, using spectator sites. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Polar

open Matrix NormedSpace
open scoped Matrix

variable {X Y E I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [Fintype I] [DecidableEq I] {n p : ℕ} {b r : ℝ}


open scoped Kronecker

theorem fuse_tensor_R (f : X × Bool → Q) :
    renameMat (fuse X Bool) (tensor f) =
      tensor (fun x => f (x,false) ⊗ₖ f (x,true)) := by
  apply rename_ext
  intro σ τ
  simp only [tensor,Matrix.of_apply,Fintype.prod_prod_type,Fintype.prod_bool,
    kroneckerMap_apply,fuse,Equiv.coe_fn_mk]
  exact prod_congr rfl fun _ _ => mul_comm _ _

theorem fuse_slot_R (x : X) (b : Bool) (A : Q) :
    renameMat (fuse X Bool) (atSlot (x,b) A) = duplicated b (atSlot x A) := by
  rw [dup_slot]
  change renameMat _ (tensor (here (x,b) A)) = tensor (here x (replica b A))
  rw [fuse_tensor_R]
  congr 1
  funext y
  cases b <;> by_cases h : y = x <;> simp [here,h,replica_zero,replica_one]

def roll (f : Fold X) : M X →ₐ[ℝ] Joint X :=
  (renameMat (fuse X Bool)).toAlgHom.comp <|
  (renameMat (renameSites Bool f.swapCopies)).toAlgHom.comp <|
  (renameMat (fuse X Bool)).symm.toAlgHom.comp (duplicated false)

variable {f : Fold X} {x y : X}

theorem roll_spin (f : Fold X) (x : X) (i : Bool) :
    roll f (s x i) = duplicated (f.move (x,false)).2 (s (f.move (x,false)).1 i) := by
  let e := fuse X Bool
  change renameMat e (renameMat (renameSites Bool f.swapCopies)
    ((renameMat e).symm (duplicated false (atSlot x (pauli i))))) = _
  unfold e
  rw [← fuse_slot_R,AlgEquiv.symm_apply_apply,rename_slot]
  exact fuse_slot_R _ _ _

theorem roll_left (hx : f.inside x) (i : Bool) :
    roll f (s x i) = duplicated false (s x i) := by
  rw [roll_spin]
  simp [Fold.move,f.disjoint _ hx]

theorem roll_right (hx : f.inside x) (i : Bool) :
    roll f (s (f.r x) i) = duplicated true (s x i) := by
  rw [roll_spin]
  simp [Fold.move,f.inv,hx]

theorem roll_field (hx : f.inside x) (hy : f.inside y) (r : ℝ) :
    roll f (field x y r) = duplicated false (field x y r) ∧
    roll f (field (f.r x) (f.r y) r) = duplicated true (field x y r) := by
  simp only [field,base,map_add,map_sub,map_mul,map_smul,map_one,roll_left hx,roll_left hy,
    roll_right hx,roll_right hy,and_self]

theorem roll_exp (f : Fold X) (A : M X) :
    (exp (roll f A)).trace = (exp A).trace * Fintype.card (State X) := by
  let e := fuse X Bool
  let d := renameSites Bool f.swapCopies
  change (exp (renameMat e (renameMat d ((renameMat e).symm (duplicated false A))))).trace = _
  rw [← rename_exp,rename_trace,← rename_exp,rename_trace,
    ← rename_trace e,rename_exp,AlgEquiv.apply_symm_apply,← dup_exp,← mul_one (duplicated false _),
    ← map_one (duplicated true),dup_trace,trace_one]

theorem compare (f : Fold X) {A B C : M X} (h : Bridge (roll f A) (roll f B) (roll f C)) :
    2 * (exp A).trace ≤ (exp B).trace + (exp C).trace := by
  have hi := h.compare
  rw [roll_exp,roll_exp,roll_exp,← add_mul,← mul_assoc] at hi
  exact le_of_mul_le_mul_right hi (by positivity)

end Polar
end Half
