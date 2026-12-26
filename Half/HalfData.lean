module

public import Half.Slide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reflection of arbitrary real bond sources. -/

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


abbrev Data (X : Type) := X → X → ℝ

def diff (v : Data X) (x y : X) := v x y - v y x
def levy (v : Data X) (x y : X) := diff v x y ^ 2
def term (v : Data X) (x y : X) := field x y (diff v x y)
def tape (f : Fold X) (v : Data X) (right : Bool) (x y : X) :=
  if f.inside x ∧ f.inside y then
    if right then v (f.r x) (f.r y) else v x y
  else if f.inside (f.r x) ∧ f.inside (f.r y) then
    if right then v x y else v (f.r x) (f.r y)
  else 0

omit [Fintype X] [DecidableEq X] in
theorem diff_swap (v : Data X) (x y : X) : diff v y x = -diff v x y := by simp [diff]

omit [Fintype X] [DecidableEq X] in
theorem levy_swap (v : Data X) (x y : X) : levy v y x = levy v x y := by
  rw [levy,diff_swap,neg_sq]; rfl

theorem term_swap (v : Data X) (x y : X) : term v y x = term v x y := by
  rw [term,diff_swap,field_swap]; rfl

def Complete (f : Fold X) : Prop := ∀ x, f.inside x ∨ f.inside (f.r x)

def Split (f : Fold X) (x y : X) := ¬(f.inside x ↔ f.inside y)

variable {f : Fold X} {g : Net E X} {x y : X}

omit [Fintype X] [DecidableEq X] in
theorem avoid (hx : f.inside x) (hy : f.inside y) (v : Data X) :
    diff (tape f v false) x y = diff v x y ∧
    diff (tape f v false) (f.r x) (f.r y) = diff v x y ∧
    diff (tape f v true) x y = diff v (f.r x) (f.r y) ∧
    diff (tape f v true) (f.r x) (f.r y) = diff v (f.r x) (f.r y) := by
  simp [diff,tape,f.inv,hx,hy,f.disjoint _ hx,f.disjoint _ hy]

omit [Fintype X] [DecidableEq X] in
theorem remove (hx : f.inside x) (v : Data X) (b : Bool) :
    diff (tape f v b) x (f.r x) = 0 := by
  simp [diff,tape,f.inv,hx,f.disjoint _ hx]

def relation (f : Fold X) (v : Data X) (x y : X) :=
  let F (w : Data X) := roll f (term w x y) + roll f (term w (f.r x) (f.r y))
  let G (w : Data X) := levy w x y + levy w (f.r x) (f.r y)
  Bridge (F v) (F (tape f v false)) (F (tape f v true)) ∧
    G (tape f v false) + G (tape f v true) +
      (if Split f x y then 4 * levy v x y else 0) = 2 * G v

theorem together (hx : f.inside x) (hy : f.inside y) (v : Data X) :
    relation f v x y := by
  obtain ⟨a,b,c,d⟩ := avoid hx hy v
  simp only [relation,term,levy,a,b,c,d,Split,hx,hy,iff_self,not_true_eq_false,ite_false]
  exact ⟨interior hx hy ..,by ring⟩

theorem apart (hx : f.inside x) (v : Data X) : relation f v x (f.r x) := by
  simp only [relation,f.inv,term_swap v x (f.r x),term_swap (tape f v false) x (f.r x),
    term_swap (tape f v true) x (f.r x),levy_swap v x (f.r x),
    levy_swap (tape f v false) x (f.r x),levy_swap (tape f v true) x (f.r x)]
  have h := crossing hx (diff v x (f.r x))
  simp [term,levy,remove hx,Split,hx,f.disjoint _ hx]
  exact ⟨by simpa [zero_field] using h.add h,by ring⟩

theorem relate (hc : Complete f) (h : f.Allowed x y) (v : Data X) : relation f v x y := by
  rcases hc x with hx|hx <;> rcases hc y with hy|hy
  · exact together hx hy _
  · rw [← h.1 hx hy]; exact apart hx _
  · rw [← h.2 hy hx]
    have hh := apart hy v
    simp only [relation,f.inv,Split,hy,f.disjoint _ hy,iff_false,iff_true,
      not_true_eq_false,not_false_eq_true,ite_true] at hh ⊢
    simpa only [levy_swap v (f.r y) y,add_comm] using hh
  have hh := together hx hy v
  have ha : ¬ f.inside x := fun h => f.disjoint _ h hx
  have hb : ¬ f.inside y := fun h => f.disjoint _ h hy
  simp only [relation,Split,f.inv,hx,hy,ha,hb,iff_self,
    not_true_eq_false,ite_false] at hh ⊢
  simpa only [add_comm] using hh

end Polar
end Half
