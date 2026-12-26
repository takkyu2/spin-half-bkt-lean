module

public import Half.Dominate
public import Half.Graph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sheet exchange with two prescribed insertions on a double cover. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

open NormedSpace Matrix

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E]
  {g : Net E X} {c : ℝ}

def sheets (X : Type) : Fold (X × Bool) where
  r x := (x.1,!x.2)
  inside x := x.2 = false
  inv x := by simp
  disjoint x := by simp
  either x := by rcases x with ⟨z,_|_⟩ <;> simp

def both (x y : X) (t : Bool) :=
  bond (x,false) (y,t) + bond (x,true) (y,!t)

theorem dom_both (x y : X) (t : Bool) :
    (sheets X).Dom (both x y false) (both x y t) := by
  let f := sheets X
  let u := (x,false)
  let v := (y,false)
  have hx : f.inside u := rfl
  have hy : f.inside v := rfl
  cases t
  · constructor
    · exact (f.bond_pos hx hy).add (f.bond_pos hx hy)
    rw [sub_self]
    simpa using Fold.Pos.smul (show RealNN 0 from ⟨0,le_rfl,by simp⟩) (Fold.Pos.one f)
  constructor
  · have h := ((f.total_pos u true).mul (f.total_pos v false)).add
      ((f.total_pos u false).mul (f.total_pos v true))
    refine Eq.mpr (congrArg f.Pos ?_) h
    change both x y false + both x y true = _
    simp only [both,bond,Fold.total,u,v,f,sheets,Bool.not_false,Bool.not_true,mul_add,add_mul]
    abel
  have h := (f.delta_pair hx hy true).add (f.delta_pair hx hy false)
  refine Eq.mpr (congrArg f.Pos ?_) h
  change both x y false - both x y true = _
  simp only [both,bond,Fold.delta,u,v,f,sheets,Bool.not_false,Bool.not_true,mul_sub,sub_mul]
  abel

theorem cover_energy (c : ℝ) (g : Net E X) (s : E → Bool) :
    energy c (cover g s) = (c:ℂ) • ∑ e, both (g e true) (g e false) (s e) := by
  rw [energy_eq,Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  cases h : s e <;> simp [cover,switchSheet,h,both,add_comm]

theorem dom_energy (hc : 0 ≤ c) (g : Net E X) (s : E → Bool) :
    (sheets X).Dom (energy c (cover g (plainSheets E))) (energy c (cover g s)) := by
  rw [cover_energy,cover_energy]
  exact (Fold.Dom.sum fun e => dom_both (g e true) (g e false) (s e)).smul hc

def exch (X : Type) : Equiv.Perm (X × Bool) :=
  ⟨fun x => (x.1,!x.2),fun x => (x.1,!x.2),by intro; simp,by intro; simp⟩

omit [Fintype X] [DecidableEq X] [Fintype E] in
theorem deck (g : Net E X) (s : E → Bool) :
    Match (exch X) (cover g s) (cover g s) := by
  refine ⟨exch E,?_⟩
  rintro ⟨e,b⟩
  left
  refine ⟨rfl,?_⟩
  change (g e false,!switchSheet (s e) b) = (g e false,switchSheet (s e) (!b))
  cases h : s e <;> simp [switchSheet]

theorem both_num (g : Net E X) (s : E → Bool) (c : ℝ) (x y : X) (t : Bool) :
    (exp (energy c (cover g s)) * both x y t).trace.re =
      2 * numerator c (cover g s) (x,false) (y,t) := by
  have h : numerator c (cover g s) (x,false) (y,t) = numerator c (cover g s) (x,true) (y,!t) :=
    (deck g s).num c (x,false) (y,t)
  unfold numerator at *
  rw [both,mul_add,trace_add,Complex.add_re,← h,two_mul]

end Half
