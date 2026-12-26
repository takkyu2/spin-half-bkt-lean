module

public import Half.QuotientGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Integer Chebyshev distance and unit steps on a quotient of the lattice. -/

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


variable {i u v' : Sites m l}

theorem within_some (i j : Sites m l) : ∃ r, Within r i j := by
  let x := lift (i-j)
  refine ⟨x.1.natAbs+x.2.natAbs,x,?_,by unfold x; rw [projected,add_sub_cancel]⟩
  simp only [Near,Prod.fst_zero,Prod.snd_zero,sub_zero,abs_le]
  omega

def rad (i j : Sites m l) : ℕ := Nat.find (within_some i j)

theorem within_rad (i j : Sites m l) : Within (rad i j) i j := Nat.find_spec (within_some i j)

theorem rad_le : rad i u ≤ r ↔ Within r i u :=
  ⟨fun h => (within_rad ..).upper h,fun h => Nat.find_min' _ h⟩

theorem rad_self (i : Sites m l) : rad i i = 0 :=
  Nat.eq_zero_of_le_zero (rad_le.mpr (.self ..))

theorem triangle (i u v : Sites m l) : rad i v ≤ rad i u + rad u v :=
  rad_le.mpr ((within_rad ..).plus (within_rad ..))

theorem near_bound (i u : Sites m l) : Within r i u → rad i v' ≤ r+rad u v' :=
  fun h => rad_le.mpr (h.plus (within_rad ..))

omit [NeZero m] [NeZero l] in
theorem unit_step (i : Sites m l) (b : Bool) : Within 1 (i-Modes.dir b) i := by
  refine ⟨-e b,?_,by rw [map_neg,project_e,sub_eq_add_neg]⟩
  simpa using near_minus b (0:P)

theorem one_lipschitz (i u : Sites m l) (b : Bool) :
    |(rad i u:ℝ)-rad (i-Modes.dir b) u| ≤ 1 := by
  have h₁ := near_bound (v':=u) _ _ (unit_step i b)
  have h₂ := near_bound (v':=u) _ _ (unit_step i b).symm
  rw [abs_le]
  have h₁' : (rad (i-Modes.dir b) u:ℝ) ≤ 1+rad i u := by exact_mod_cast h₁
  have h₂' : (rad i u:ℝ) ≤ 1+rad (i-Modes.dir b) u := by exact_mod_cast h₂
  constructor <;> linarith


end Vortex

end Sheet
end Half
