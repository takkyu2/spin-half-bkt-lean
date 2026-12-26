module

public import Half.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! A horizontal circuit under the quarter twist is exactly one modulo four after every integer correction. -/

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


open Scene (reach)
variable {p : ℕ} {q : ℝ}


def circuit (n : ℕ) (z : Photo a K m l) (y : ℕ) :=
  ∑ x ∈ range m, (spiral true z).corrected n false (x,y)

variable (z : Photo a K m l)

omit [NeZero l] in
theorem circuit_turn (n y : ℕ) : turn (circuit n z y) = turn 1 := by
  let F (x : ℕ) := ((spiral true z).node (x,y)).1
  have he (x : ℕ) :
      turn ((spiral true z).corrected n false (x,y)) = F (x+1) - F x := by
    rw [Scene.corrected_turn]
    simp [F,e,axis]
  rw [circuit,map_sum]
  simp only [he,sum_range_sub]
  have hh := one_turn z (0,y)
  simp only [Prod.mk_add_mk,zero_add,add_zero] at hh
  unfold F
  rw [hh,Nat.cast_zero,rise]
  simp

omit [NeZero l] in
theorem circuit_abs (n y : ℕ) : 1 ≤ |circuit n z y| := by
  obtain ⟨k,hk⟩ := turn_eq.mp (circuit_turn z n y)
  rcases le_or_gt 0 k with h|h
  · exact (show 1 ≤ circuit n z y by linarith [show (0:ℝ) ≤ k by exact_mod_cast h]).trans
      (le_abs_self _)
  have hv : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
  exact (show 1 ≤ -circuit n z y by linarith).trans (neg_le_abs _)

def perfect (n : ℕ) (z : Photo a K m l) (i : Sites m l) :=
  (spiral true z).corrected n false (lift i)

omit [NeZero l] in
theorem circuit_eq (n : ℕ) (y : ZMod l) :
    ∑ x, perfect n z (x,y) = circuit n z y.val := by
  rw [Modes.residues,circuit]
  refine sum_congr rfl fun x hx => ?_
  simp only [perfect,lift,ZMod.val_natCast_of_lt (mem_range.mp hx)]

theorem no_fault (hz : ¬broken n z) (x y : ℕ)
    (hy : reach n+1 ≤ y) (ht : y+(reach n+1) < l) :
    (spiral true z).residue n (x,y) = 0 := by
  have he : Inside (reach n+1) l (project m l (x,y)).2 := by
    simp only [project,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Int.cast_natCast,Inside,
      ZMod.val_natCast_of_lt (show y < l by omega)]
    exact ⟨hy,ht⟩
  by_contra hh
  exact hz ⟨_,he,by rwa [fault,spiral_residue _ _ _ (x,y) rfl]⟩


end Vortex

end Sheet
end Half
