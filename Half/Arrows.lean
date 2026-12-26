module

public import Half.Near
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Oriented displacement classes and the action of mirrors on faces. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


abbrev Dir := Bool × Bool

def opp (d : Dir) : Dir := (!d.1,!d.2)
def bounce (b : Bool) (d : Dir) : Dir := if b then (d.1,!d.2) else (!d.1,d.2)
def other (b : Bool) : Equiv.Perm Dir :=
  ⟨bounce (!b),bounce (!b),by intro d; cases b <;> simp [bounce],
    by intro d; cases b <;> simp [bounce]⟩

def corner (d : Dir) : P := (if d.1 then 0 else 1,if d.2 then 0 else 1)
def ray (v : Bool) (n : ℕ) : ℤ := if v then n else -(n:ℤ)

structure Move where
  x : ℕ
  y : ℕ
  ticket : ℕ

variable (h : Move) (d : Dir) (b : Bool)

def Move.toP (h : Move) (d : Dir) : P := (ray d.1 h.x,ray d.2 h.y)
def Move.horiz (h : Move) (d : Dir) := axis false (ray d.1 h.x)
def Move.vert (h : Move) (d : Dir) := axis true (ray d.2 h.y)

@[simp] theorem opp_opp : opp (opp d) = d := by simp [opp]

@[simp] theorem bounce_twice : bounce b (bounce b d) = d := by cases b <;> simp [bounce]

theorem opp_bounce : opp (bounce b d) = other b d := by
  change _ = bounce (!b) d
  cases b <;> simp [opp,bounce]

theorem bounce_opp : bounce b (opp d) = other b d := by
  change _ = bounce (!b) d
  cases b <;> simp [opp,bounce]

theorem near_corner (z : P) : Near 1 (z+corner d) z := by
  rcases d with ⟨_|_,_|_⟩ <;> simp [corner,Near]

theorem bounce_corner (a z : P) :
    around b a (z+corner d) = onFace b a z + corner (bounce b d) := by
  rw [onFace,across]
  rcases d with ⟨_|_,_|_⟩ <;> cases b <;> simp [mir,corner,bounce,e,axis,Prod.ext_iff,sub_eq_add_neg]

@[simp] theorem ray_neg (v : Bool) (n : ℕ) : ray (!v) n = -ray v n := by
  cases v <;> simp [ray]

@[simp] theorem ray_size (v : Bool) (n : ℕ) : |ray v n| = n := by
  cases v <;> simp [ray]

theorem Move.split : h.toP d = h.horiz d + h.vert d := by simp [toP,horiz,vert,axis]

@[simp] theorem Move.opposite : h.toP (opp d) = -h.toP d := by simp [opp,toP]

theorem Move.mirror : mir b (h.toP d) = h.toP (bounce b d) := by
  cases b <;> simp [mir,toP,bounce]

def Move.Fits (h : Move) (r : ℕ) := h.x ≤ r ∧ h.y ≤ r

theorem Move.near {r : ℕ} (hh : h.Fits r) (z : P) : Near r (z+h.toP d) z := by
  simpa [Near,toP] using And.intro hh.1 hh.2


end Vortex

end Sheet
end Half
