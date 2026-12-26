module

public import Half.Angular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Working on the universal square lattice in units of measurement cells. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


abbrev P := ℤ × ℤ

def Near (s : ℕ) (x y : P) : Prop := |x.1-y.1| ≤ s ∧ |x.2-y.2| ≤ s

instance (s : ℕ) (x y : P) : Decidable (Near s x y) := by unfold Near; infer_instance

def axis (d : Bool) (t : ℤ) : P := if d then (0,t) else (t,0)
def e (d : Bool) : P := axis d 1

def mir (d : Bool) (x : P) : P :=
  if d then (x.1,-x.2) else (-x.1,x.2)

def around (d : Bool) (a x : P) := a + mir d x
def onFace (d : Bool) (a x : P) := around d a x - e d
def onEdge (d b : Bool) (a x : P) := around d a x - if b = d then e d else 0

variable {s t r : ℕ} {x y z : P}

theorem Near.upper (h : Near s x y) (he : s ≤ t) : Near t x y :=
  ⟨h.1.trans (by omega),h.2.trans (by omega)⟩

theorem Near.self (x : P) (s : ℕ) : Near s x x := by simp [Near]

theorem Near.symm (h : Near s x y) : Near s y x := by
  simpa only [Near,abs_sub_comm y.1 x.1,abs_sub_comm y.2 x.2] using h

theorem Near.shift (h : Near s x y) (z : P) : Near s (x+z) (y+z) := by simpa [Near] using h

theorem Near.plus (h : Near s x y) (hh : Near t y z) : Near (s+t) x z := by
  simp only [Near,abs_le] at *
  constructor <;> omega

theorem Near.join (h : Near s x y) (hh : Near t y z) (he : s+t ≤ r) : Near r x z :=
  (h.plus hh).upper he

theorem Near.add {u v : P} (h : Near s x y) (hh : Near t u v) : Near (s+t) (x+u) (y+v) := by
  simp only [Near,Prod.fst_add,Prod.snd_add,abs_le] at *
  constructor <;> omega

theorem Near.swap (h : Near s x y) : Near s x.swap y.swap := ⟨h.2,h.1⟩

theorem near_axis (d : Bool) (x : P) {i : ℤ} (hi : |i| ≤ s) : Near s (x+axis d i) x := by
  cases d <;> simp [Near,axis,hi]

theorem near_e (d : Bool) (x : P) : Near 1 (x+e d) x := near_axis _ _ (by norm_num)

theorem near_minus (d : Bool) (x : P) : Near 1 (x-e d) x := by
  simpa using (near_e d (x-e d)).symm

theorem mir_add (d : Bool) (x y : P) : mir d (x+y) = mir d x + mir d y := by
  cases d <;> simp [mir,add_comm]

theorem mir_sub (d : Bool) (x y : P) : mir d (x-y) = mir d x - mir d y := by
  cases d <;> simp [mir,sub_eq_add_neg,add_comm]

theorem across (d : Bool) (a x y : P) : around d a (x+y) = around d a x + mir d y := by
  rw [around,around,mir_add,add_assoc]

theorem mirrored (d : Bool) (a x y : P) : onFace d a (x+y) = onFace d a x + mir d y := by
  rw [onFace,onFace,across]
  abel

theorem near_mir (d : Bool) (a : P) (h : Near s x y) :
    Near s (around d a x) (around d a y) := by
  cases d <;> simp [Near,around,mir,abs_le] at h ⊢ <;> constructor <;> omega


end Vortex

end Sheet
end Half
