module

public import Half.QuotientGrid
public import Half.LayerMoves
public import Half.Scope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! The periodic lift of a panel and its residual charges. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


open Phase
variable {m l a K k n j r s t : ℕ} {x y z : P} {b c : Bool}


variable [NeZero a] [NeZero m] [NeZero l] {w v : ℕ} [NeZero w] [NeZero v]

set_option synthInstance.maxSize 512


abbrev Coins (K : ℕ) := Fin K → Bool
abbrev Label (K : ℕ) := Aux (Coins K)
abbrev Photo (a K m l : ℕ) [NeZero a] := Panel a (Label K) m l

def ticket (u : Coins K) (i : ℕ) := if h : i < K then u ⟨i,h⟩ else false

def pix (z : Photo a K m l) (x : P) := z x.1 x.2

def photo (z : Photo a K m l) : Scene where
  node x := read (pix z x)
  light i x := ticket (pix z x).2.2 i

def atPoint (S : Scene) (x : P) : Scene where
  node y := S.node (y+x)
  light i y := S.light i (y+x)

theorem shifted (S : Scene) (x : P) : (atPoint S x).Shift x S :=
  Scene.Shift.of_nodes (fun _ => rfl) (fun _ _ => rfl)

variable (z : Photo a K m l) {i u : Sites m l}

omit [NeZero m] [NeZero l] in
theorem pix_eq (h : project m l x = project m l y) : pix z x = pix z y := by
  exact congrArg (fun j : Sites m l => z j.1 j.2) h

omit [NeZero m] [NeZero l] in
theorem photo_period (h : project m l x = 0) : (photo z).Shift x (photo z) := by
  have he (y : P) : pix z y = pix z (y+x) := pix_eq z (by rw [map_add,h,add_zero])
  refine Scene.Shift.of_nodes ?_ ?_
  · intro y
    change read (pix z y) = read (pix z (y+x))
    rw [he y]
  intro i y
  change ticket (pix z y).2.2 i = ticket (pix z (y+x)).2.2 i
  rw [he y]

def survivor (n : ℕ) (z : Photo a K m l) (i : Sites m l) := (photo z).residue n (lift i)
def response (n : ℕ) (b : Bool) (z : Photo a K m l) (i : Sites m l) :=
  ((photo z).layer n b (lift i):ℝ)
def angleAt (b : Bool) (z : Photo a K m l) (i : Sites m l) := (photo z).link b (lift i)
def tally (n : ℕ) (b : Bool) (z : Photo a K m l) (i : Sites m l) :=
  (photo z).corrected n b (lift i)

theorem congruent (x : P) (h : project m l x = i) : (photo z).Shift (x-lift i) (photo z) :=
  photo_period z (by rw [map_sub,h,projected,sub_self])

theorem survivor_eq (n : ℕ) (x : P) (h : project m l x = i) :
    survivor n z i = (photo z).residue n x := by
  rw [survivor,(congruent z x h).residue_eq,add_sub_cancel]

theorem response_eq (n : ℕ) (b : Bool) (x : P) (h : project m l x = i) :
    response n b z i = ((photo z).layer n b x:ℝ) := by
  rw [response,(congruent z x h).layer_eq,add_sub_cancel]

theorem angle_eq (b : Bool) (x : P) (h : project m l x = i) :
    angleAt b z i = (photo z).link b x := by
  rw [angleAt,(congruent z x h).links,add_sub_cancel]

theorem tally_eq (n : ℕ) (b : Bool) (x : P) (h : project m l x = i) :
    tally n b z i = (photo z).corrected n b x := by
  rw [tally,(congruent z x h).corrected_eq,add_sub_cancel]


end Vortex

end Sheet
end Half
