module

public import Half.OpenTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! The contraction at an internal bond and the special role of a fixed column. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Arcs

open Matrix

variable {Ω Λ X : Type} [Fintype X] [DecidableEq X]


open scoped Kronecker
variable {V : Set (Ω → Vec)} {f : Fold X} {x y : X}

def leg (f : Fold X) (x : X) (b : Bool) (v : Vec) : SpinMat 0 X :=
  v false • f.total x b + v true • (chirality b • f.delta x b)

theorem packed_leg (hx : f.inside x) (b : Bool) (v : Vec) :
    f.pack (leg f x b v) = atSlot x (vertexOp b v) := by
  simp only [leg,Fold.total,Fold.delta,map_add,map_sub,map_smul,Fold.pack_spin,
    Fold.move,hx,f.disjoint _ hx,f.inv,ite_true,ite_false,Bool.false_eq_true,
    vertexOp,mixed,physical,replicated]

theorem pure_leg (hx : f.inside x) {v} (hv : v ∈ V) (b : Bool) :
    Pure f V (fun p => f.pack (leg f x b (v p))) := by
  simp only [packed_leg hx]
  apply single
  simp only [Local,hx,ite_true,change_vertex,switch]
  exact ((Open.rank (.a hv) (.b _)).scale (Good.two V)).add (.rank (.b _) (.a hv))

theorem fixed_act (hx : f.r x = x) (b : Bool) :
    Acts f V (fun _ => siteSpin 0 x b) := by
  have hu : ¬ f.inside x := fun h => f.off h hx.symm
  apply act
  simp only [Fold.pack_spin,Fold.move,Bool.false_eq_true,ite_false,hx,hu]
  apply single
  simp only [Local,hu,ite_false]
  refine ⟨_,?_,fun _ => rfl⟩
  rintro ⟨i,u⟩ ⟨j,v⟩
  simp only [replica_zero,kroneckerMap_apply,Matrix.one_apply]
  split
  · rw [mul_one]
    cases b
    · exact ⟨_,plus_nn 0 i j,rfl⟩
    exact ⟨_,plus_nn 0 j i,rfl⟩
  exact ⟨0,le_rfl,by simp⟩

theorem leg_left (f : Fold X) (x : X) (b : Bool) :
    leg f x b (basis false) = f.total x b := by simp [leg,basis]

theorem total_act (x : X) (b : Bool) (hv : (fun _ : Ω => basis false) ∈ V) :
    Acts f V (fun _ => f.total x b) := by
  rcases f.either x with hx|hx|hx
  · simpa only [leg_left] using act (pure_leg hx hv b)
  · simpa only [leg_left,Fold.total,f.inv,add_comm] using act (pure_leg hx hv b)
  simp only [Fold.total,hx]
  exact (fixed_act hx b).add (fixed_act hx b)

theorem interior_act (hx : f.inside x) (hy : f.inside y) (b : Bool) :
    Acts f V (fun _ => siteSpin 0 x b * siteSpin 0 y (!b) +
      siteSpin 0 (f.r x) b * siteSpin 0 (f.r y) (!b)) := by
  let T (v : Vec) := leg f x b v * leg f y (!b) v
  have h : Acts f V (fun _ => T (basis false)+T (basis true)) := by
    apply bond_act
    · intro P U v hv
      simp only [T,map_mul]
      exact (pure_leg hx hv b).mul (pure_leg hy hv _)
    intro i t
    simp only [T,leg,Pi.smul_apply,smul_eq_mul,← smul_smul,← smul_add,Matrix.smul_mul,
      Matrix.mul_smul,sq]
  have ht := h.smul (r := 1/2) ⟨1/2,by norm_num,by norm_num⟩
  convert ht using 1
  funext p
  have hr (x : X) (b) : leg f x b (basis true) = chirality b • f.delta x b := by simp [leg,basis]
  simp only [T,leg_left,hr,one_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    show chirality (!b) * chirality b = 1 by cases b <;> simp [chirality]]
  simp only [Fold.delta,Fold.total,add_mul,mul_add,mul_sub,sub_mul]
  module

end Arcs
end Half
