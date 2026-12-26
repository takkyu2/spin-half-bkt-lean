module

public import Half.WordBounded
public import Half.Choices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! The failure probability beats the required rate after the union over all partner locations. -/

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


set_option exponentiation.threshold 5000

variable {ρ C D B : ℝ} {hr : Ready ρ a}


variable {ι : Type} [Fintype ι] {f : ι → Sites m l} {i u : Sites m l}


theorem blocked_rare (hr : Ready ρ a) (h : Big n) (hK : 2^n ≤ K) :
    Rare (prob hr m l (Label K)) (blocked n) (gapSize n) (shape ρ m l) (demand n) := by
  intro ι _ f hf
  refine select _ (disc_exp h (r:=2^n) (by omega)) _ (noHit n f)
    (fun z hz => block_choice z hz) (D:=(2:ℝ)^(n/2)/256) ?_ ?_
  · intro g
    refine (avoidance hr hK hf g).trans (Real.exp_le_exp.mpr ?_)
    linarith [shape_nn hr.nn m l]
  have ht : 10^40 * (n:ℝ) ≤ 2^(n/2) := by exact_mod_cast room_half h
  unfold demand
  linarith [Nat.cast_nonneg (α:=ℝ) n]


end Vortex

end Sheet
end Half
