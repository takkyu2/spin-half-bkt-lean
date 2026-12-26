module

public import Half.Legs
public import Half.Straight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Equivariance of a unit flow along one leg, including both path orderings. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


variable {L M : Lights} {q p : Field} {x y z a : P} {d f : Dir} {h : Move} {b c : Bool} {r s : ℕ}


def modSign (b c : Bool) : ℤ := if b = c then -1 else 1

theorem leg_offset (b c u : Bool) (a x : P) {n i : ℕ} (hi : i ∈ range n) :
    onFace b a (x+axis c (offset u i)+axis c (ray u n)) =
    onEdge b (!c) a x + axis c (offset (if b = c then u else !u) (n-1-i)) := by
  have := mem_range.mp hi
  cases b <;> cases c <;> cases u <;>
    simp [onFace,onEdge,around,mir,offset,axis,ray,e,Prod.ext_iff] <;> omega

theorem line_mirror (b c u : Bool) (n : ℕ) (a x : P)
    (hh : ∀ y, q y = p (onFace b a (y+axis c (ray u n)))) :
    line c u n q x = modSign b (!c) *
      line c (if b = c then u else !u) n p (onEdge b (!c) a x) := by
  have he : dirSign u = modSign b (!c) * dirSign (if b = c then u else !u) := by
    cases b <;> cases c <;> cases u <;> decide
  rw [line,line,← mul_assoc,← he]
  conv_rhs => rw [← sum_range_reflect]
  exact congrArg (dirSign u * ·) (sum_congr rfl fun i hi =>
    (hh _).trans (congrArg p (leg_offset b c u a x hi)))

def stream (L : Lights) (q : Field) (h : Move) (c : Bool) (x : P) :=
  ∑ d, line c (signAt c d) (sizeAt c h) (traffic L q h d c) x

theorem Reflected.stream_eq (u : Reflected b a L M q p) (h : Move) (c : Bool) (x : P) :
    stream L q h c x = modSign b (!c) * stream M p h c (onEdge b (!c) a x) := by
  rw [stream,stream,mul_sum]
  refine Fintype.sum_equiv (other b) _ _ fun d => ?_
  rw [leg_sign]
  exact line_mirror b c _ _ a x (u.traffic_eq h d c)


end Vortex

end Sheet
end Half
