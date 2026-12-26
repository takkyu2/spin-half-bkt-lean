module

public import Half.Best
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Gaussian domination for arbitrary real flows on an even torus. -/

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


theorem rect_unique {e f : Edge n p} (hx : e.1 = f.1) (hy : rectTip e = rectTip f) : e = f := by
  rcases e with ⟨x,u⟩
  rcases f with ⟨y,v⟩
  change x = y at hx
  subst y
  cases u <;> cases v <;> simp [rectTip,one_ne_zero_coord] at hy ⊢

theorem second_step (x : Coord n) : x + 1 + 1 ≠ x := by
  intro h
  have he : (1:Coord n) + 1 = 0 := add_left_cancel
    ((add_assoc x 1 1).symm.trans (h.trans (add_zero _).symm))
  have hh := congrArg ZMod.val he
  rw [ZMod.val_add,ZMod.val_zero,ZMod.val_one'' (by unfold side; omega),
    Nat.mod_eq_of_lt (by unfold side; omega)] at hh
  omega

theorem rect_reverse (e f : Edge n p) (hx : e.1 = rectTip f) : rectTip e ≠ f.1 := by
  rcases e with ⟨x,u⟩
  rcases f with ⟨y,v⟩
  change x = _ at hx
  subst x
  rcases y with ⟨a,b⟩
  cases u <;> cases v <;> simp [rectTip,second_step,one_ne_zero_coord]

theorem encode (v : Edge n p → ℝ) : ∃ w, wired (gridNet n p) w = raw (gridNet n p) v := by
  let P (x y : Rect n p) := ∃ e : Edge n p, e.1 = x ∧ rectTip e = y
  let w (x y : Rect n p) := if h : P x y then v (Classical.choose h) else 0
  refine ⟨w,sum_congr rfl (fun e _ => ?_)⟩
  have hx : P e.1 (rectTip e) := ⟨e,rfl,rfl⟩
  have hy : ¬ P (rectTip e) e.1 := by
    rintro ⟨f,h,k⟩
    exact rect_reverse f e h k
  have hh : Classical.choose hx = e :=
    rect_unique (Classical.choose_spec hx).1 (Classical.choose_spec hx).2
  change field e.1 (rectTip e) (w e.1 (rectTip e) - w (rectTip e) e.1) =
    field e.1 (rectTip e) (v e)
  unfold w
  rw [dite_eq_left hx,dite_eq_right hy,hh,sub_zero]

def Dom (g : Net E X) (r : ℝ) : Prop :=
  ∀ v, (exp (r • raw g v)).trace ≤ (exp (r • exchange g)).trace

theorem gaussian (h : Even (side n)) (k : Even (side p)) (hr : 0 ≤ r) :
    Dom (gridNet n p) r := by
  intro v
  obtain ⟨w,hw⟩ := encode v
  rw [← hw]
  exact reduce (every h k) hr w

end Polar
end Half
