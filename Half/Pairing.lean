module

public import Half.Arrows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! A trial uses one independent bit at each site. Only mutual offers can match. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


abbrev Field := P → ℤ
abbrev Lights := ℕ → P → Bool

variable {L M : Lights} {q p : Field} {x y z a : P} {d f : Dir} {h : Move} {b : Bool} {r : ℕ}


def offers (L : Lights) (h : Move) (x : P) (d : Dir) :=
  ∀ f : Dir, L h.ticket (x + corner f) = decide (f = d)

def accepts (L : Lights) (h : Move) (x : P) (d : Dir) :=
  offers L h x d ∧ offers L h (x+h.toP d) (opp d)

def pin (L : Lights) (q : Field) (h : Move) (x : P) (d : Dir) : ℤ :=
  if accepts L h x d then min (max (q x) 0) (max (-q (x+h.toP d)) 0) else 0

def advance (L : Lights) (q : Field) (h : Move) : Field :=
  fun x => q x - ∑ d, (pin L q h x d - pin L q h (x+h.toP d) (opp d))

theorem offers.unique (u : offers L h x d) (v : offers L h x f) : d = f := by
  simpa using (u d).symm.trans (v d)

theorem accepts.back (u : accepts L h x d) : accepts L h (x+h.toP d) (opp d) :=
  ⟨u.2,by simpa using u.1⟩

theorem pin_null (u : ¬accepts L h x d) : pin L q h x d = 0 ∧
    pin L q h (x+h.toP d) (opp d) = 0 := by
  have hu : ¬ accepts L h (x+h.toP d) (opp d) := fun e => u (by simpa using e.back)
  simp [pin,u,hu]

theorem accepted (q : Field) (u : accepts L h x d) :
    advance L q h x =
      q x - (min (max (q x) 0) (max (-q (x+h.toP d)) 0) -
        min (max (q (x+h.toP d)) 0) (max (-q x) 0)) := by
  unfold advance
  rw [sum_eq_single d]
  · simp [pin,u,u.back]
  · intro f _ hf
    obtain ⟨h₁,h₂⟩ := pin_null (q:=q) (show ¬accepts L h x f from
      fun v => hf (v.1.unique u.1))
    rw [h₁,h₂,sub_zero]
  simp

theorem untouched (q : Field) (u : ¬∃ d, accepts L h x d) : advance L q h x = q x := by
  have he (d) := pin_null (q:=q) (show ¬accepts L h x d from fun v => u ⟨d,v⟩)
  simp only [advance,(he _).1,(he _).2,sub_zero,sum_const_zero]

def Remains (p q : Field) :=
  ∀ x, (0 ≤ p x ∧ p x ≤ q x) ∨ (q x ≤ p x ∧ p x ≤ 0)

theorem Remains.refl (q : Field) : Remains q q := fun _ => by omega

theorem Remains.trans {q' : Field} (u : Remains p q') (v : Remains q' q) : Remains p q :=
  fun x => by have := u x; have := v x; omega

theorem Remains.support (u : Remains p q) (v : p x ≠ 0) : q x ≠ 0 := by have := u x; omega

theorem Remains.abs (u : Remains p q) (x : P) : |p x| ≤ |q x| := by
  have := u x; have := le_abs_self (q x); have := neg_le_abs (q x)
  rw [abs_le]; omega

theorem survives (L : Lights) (q : Field) (h : Move) : Remains (advance L q h) q := by
  intro x
  by_cases hu : ∃ d, accepts L h x d
  · obtain ⟨d,hd⟩ := hu
    rw [accepted q hd]; omega
  rw [untouched q hu]; omega

def Alike (x y : ℤ) := (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)

theorem Remains.alike (u : Remains p q) (v : Alike (q x) (q y)) : Alike (p x) (p y) := by
  have := u x; have := u y; unfold Alike at *; omega

theorem resolved (q : Field) (u : accepts L h x d) :
    Alike (advance L q h x) (advance L q h (x+h.toP d)) := by
  rw [accepted q u,accepted q u.back,Move.opposite,add_neg_cancel_right]
  unfold Alike
  omega


end Vortex

end Sheet
end Half
