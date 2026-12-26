module

public import Half.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-! Symmetric and antisymmetric letters for a mirror that can have fixed sites. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

open Matrix
open scoped Matrix

variable {X : Type} [Fintype X] [DecidableEq X]

def bond (x y : X) := siteSpin 0 x true * siteSpin 0 y false +
  siteSpin 0 x false * siteSpin 0 y true

theorem commuteSpin {x y : X} (h : x ≠ y) (a b : Bool) :
    siteSpin 0 x a * siteSpin 0 y b = siteSpin 0 y b * siteSpin 0 x a := slot_comm h _ _

theorem bond_swap (x y : X) : bond x y = bond y x := by
  by_cases h : x = y
  · rw [h]
  unfold bond
  rw [commuteSpin h,commuteSpin h false,add_comm]

namespace Fold
variable (f : Fold X) {x y : X}

def total (x : X) (b : Bool) := siteSpin 0 x b + siteSpin 0 (f.r x) b
def delta (x : X) (b : Bool) := siteSpin 0 x b - siteSpin 0 (f.r x) b

omit [Fintype X] [DecidableEq X] in
theorem off (hx : f.inside x) : x ≠ f.r x := by
  intro h
  exact f.disjoint _ hx (h ▸ hx)

theorem interior (hx : f.inside x) (b : Bool) :
    f.Pos (f.total x b) ∧ f.Pos (chirality b • f.delta x b) := by
  have h (a : Bool) := Generated.letter (F := localWord f.alphabet) (x,a,b)
  simp only [localWord,alphabet,hx,ite_true,mixed,physical,replicated] at h
  constructor
  · unfold Pos total
    rw [map_add,pack_spin,pack_spin]
    simpa only [move,f.inv,hx,f.disjoint _ hx,Bool.false_eq_true,ite_false,ite_true,map_add]
      using h false
  unfold Pos delta
  rw [map_smul,map_sub,pack_spin,pack_spin]
  simpa only [move,f.inv,hx,f.disjoint _ hx,Bool.false_eq_true,ite_false,ite_true,map_smul,map_sub]
    using h true

theorem fixed (hx : f.r x = x) (b : Bool) : f.Pos (siteSpin 0 x b) := by
  have hu : ¬ f.inside x := fun h => f.off h hx.symm
  have h := Generated.letter (F := localWord f.alphabet) (x,false,b)
  unfold Pos
  rw [pack_spin]
  simpa [localWord,alphabet,physical,replicated,hu,move,hx] using h

theorem total_pos (x : X) (b : Bool) : f.Pos (f.total x b) := by
  rcases f.either x with h|h|h
  · exact (f.interior h b).1
  · simpa only [total,f.inv,add_comm] using (f.interior h b).1
  rw [total,h]
  exact (f.fixed h _).add (f.fixed h _)

theorem delta_pair (hx : f.inside x) (hy : f.inside y) (b : Bool) :
    f.Pos (f.delta x b * f.delta y (!b)) := by
  have h := ((f.interior hx b).2).mul ((f.interior hy (!b)).2)
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    show chirality b * chirality (!b) = 1 by cases b <;> simp [chirality],one_smul] at h
  exact h

theorem combined (hx : f.inside x) (hy : f.inside y) (b : Bool) :
    f.Pos (siteSpin 0 x b * siteSpin 0 y (!b) +
      siteSpin 0 (f.r x) b * siteSpin 0 (f.r y) (!b)) := by
  have h := ((f.total_pos x b).mul (f.total_pos y (!b))).add (f.delta_pair hx hy b)
  have he := Pos.smul (show RealNN (1/2:ℂ) from ⟨1/2,by norm_num,by norm_num⟩) h
  convert he using 1
  simp only [delta,total,add_mul,mul_add,sub_mul,mul_sub]
  module

theorem bond_pos (hx : f.inside x) (hy : f.inside y) :
    f.Pos (bond x y + bond (f.r x) (f.r y)) := by
  rw [bond,bond,add_add_add_comm]
  exact (f.combined hx hy true).add (f.combined hx hy false)

theorem fixed_bond (hx : f.r x = x) (y : X) :
    f.Pos (bond x y + bond (f.r x) (f.r y)) := by
  rw [bond,bond,hx,add_add_add_comm,← mul_add,← mul_add]
  exact ((f.fixed hx true).mul (f.total_pos y false)).add
    ((f.fixed hx false).mul (f.total_pos y true))

theorem crossed (hx : f.inside x) : f.Pos (1 + bond x (f.r x)) := by
  have hp := ((f.total_pos x false).mul (f.total_pos x true)).add
    ((f.total_pos x true).mul (f.total_pos x false))
  have he := Pos.smul (show RealNN (1/2:ℂ) from ⟨1/2,by norm_num,by norm_num⟩) hp
  convert he using 1
  simp only [total,bond,add_mul,mul_add,commuteSpin (f.off hx).symm]
  linear_combination (norm := module) -(1/2:ℂ) • slot_car x - (1/2:ℂ) • slot_car (f.r x)

end Fold
end Half
