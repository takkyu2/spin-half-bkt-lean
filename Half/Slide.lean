module

public import Half.PairSites
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! A shifted coupling pays exactly half the square on the crossing. No Gaussian integral is needed. -/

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


variable {f : Fold X} {x y : X}

theorem slide (A : M X) (v : ℝ) :
    Bridge (two A A + v • (duplicated false A - duplicated true A) - (v^2/2) • 1)
      (two A A) (two A A) := by
  have h := (Bridge.of_gram (Gram.atom A (A + v • 1))).add
    (drift 0 (-(v • A) - (v^2/2) • 1))
  convert h using 1 <;>
    simp only [two,sep,map_add,map_sub,map_neg,map_smul,map_zero,map_one,add_mul,mul_add,
      Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul] <;> module

theorem crossing (hx : f.inside x) (v : ℝ) :
    Bridge (roll f (field x (f.r x) v)) (roll f (field x (f.r x) 0)) (roll f (field x (f.r x) 0)) := by
  have h := (slide (s x false) v).add (Bridge.of_gram (Gram.atom (s x true) (s x true)))
  convert h using 1 <;> simp only [field,base,map_add,map_sub,map_smul,map_one,map_mul,
    roll_left hx,roll_right hx,two,ne_eq,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,zero_div,
    zero_smul,sub_zero,add_zero]; abel

theorem interior (hx : f.inside x) (hy : f.inside y) (a b : ℝ) :
    Bridge (roll f (field x y a) + roll f (field (f.r x) (f.r y) b))
      (roll f (field x y a) + roll f (field (f.r x) (f.r y) a))
      (roll f (field x y b) + roll f (field (f.r x) (f.r y) b)) := by
  rw [(roll_field hx hy a).1,(roll_field hx hy b).2,(roll_field hx hy a).2,
    (roll_field hx hy b).1]
  exact drift ..

end Polar
end Half
