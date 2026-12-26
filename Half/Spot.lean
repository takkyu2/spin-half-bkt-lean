module

public import Half.PhaseTile
public import Half.Mesa
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One probe in a strip and its adjoint. A cut reflects one lattice spacing earlier. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}


open scoped Matrix

structure Spot where
  x : ℕ
  y : ℕ
  i : Bool
  t : ℝ

namespace Spot

variable {r d l : ℕ}

def edge (q : Spot) (n p : ℕ) : Edge n p := ((q.x,q.y),q.i)

def test (q : Spot) (n p : ℕ) (e : Edge n p) : ℝ := if e = q.edge n p then q.t else 0

def mir (q : Spot) (r : ℕ) : Spot :=
  ⟨if q.i then 2*r-1-q.x else 2*r-2-q.x, q.y,q.i,if q.i then q.t else -q.t⟩

def beam (q : Spot) (p k : ℕ) (x : ℕ) : Tile p k :=
  fun _ t v => if x = q.x then q.t * flux ((if q.i then v else t) q.y) else 0

def mirror (r : ℕ) (W : ℕ → Tile p k) (x : ℕ) : Tile p k :=
  if x < r then 0 else back (W (2*r-1-x))

theorem value (q : Spot) (a : Web n p k) :
    linear (q.test n p) a = q.t * flux (a (q.edge n p)) := by
  simp [test,linear,ite_mul]

theorem beam_score (q : Spot) (hx : q.x < side n) (a : Web n p k) :
    score (q.beam p k) a = linear (q.test n p) a := by
  rw [value,score,sum_eq_single_of_mem (q.x : Coord n) (mem_univ _)]
  · cases hi : q.i <;> simp [beam,edge,hi,hRoll,vRoll,ZMod.val_natCast_of_lt hx]
  intro z _ hz
  have he : z.val ≠ q.x := fun h => hz (by rw [← h,ZMod.natCast_zmod_val])
  simp [beam,he]

theorem mirror_score (q : Spot) (hn : side n = 2*r) (hx : q.x + 1 < r) (a : Web n p k) :
    score (mirror r (q.beam p k)) a = linear ((q.mir r).test n p) a := by
  let j := 2*r-1-q.x
  have hj : j < side n := by unfold j; omega
  have he : 2*r-1-j = q.x := by unfold j; omega
  have h₀ : ¬ j < r := by unfold j; omega
  rw [value,score,sum_eq_single_of_mem (j:Coord n) (mem_univ _)]
  · simp only [mirror,ZMod.val_natCast_of_lt hj,h₀,ite_false,back,beam,he,ite_true]
    have hh : (j:Coord n) - 1 = ↑(2*r-2-q.x:ℕ) := by
      rw [← Nat.cast_one,← Nat.cast_sub (by unfold j; omega)]
      congr 1
      unfold j; omega
    cases hi : q.i
    · simp [edge,mir,hi,hRoll,hh]
    change -(q.t * (flux (invert (vRoll a j q.y)) : ℝ)) = _
    rw [flux_neg]
    simp [edge,mir,hi,vRoll,j]
  intro x _ hne
  have hj' : x.val ≠ j := fun h => hne (by rw [← h,ZMod.natCast_zmod_val])
  have hl := x.val_lt
  have he' : 2*r-1-x.val ≠ q.x := by unfold j at hj'; omega
  unfold mirror
  split <;> simp [back,beam,he']

theorem below (q : Spot) (hx : q.x < l) {z : ℕ} (hz : l ≤ z) :
    q.beam p k z = 0 := by
  funext s t v
  simp [beam,show z ≠ q.x by omega]

end Spot


end Clock
end Half
