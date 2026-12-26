module

public import Half.BoxLow
public import Half.Address
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Test squares inherit their coordinate and adjacency properties under subdivision. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY hiding step

namespace Polar

open Matrix NormedSpace
open scoped Matrix

variable {X Y E I : Type} [Fintype X] [DecidableEq X] [Fintype Y]
  [Fintype E] [Fintype I] [DecidableEq I] {n p : ℕ} {b r : ℝ}

variable {U : Type} [Fintype U]

open Modes

variable [NeZero n] {T : Mesh X} {j : G n ↪ X} {ρ : M X} {K : ℕ}

variable {a m l : ℕ} [NeZero a] [NeZero m] [NeZero l] [NeZero p]


structure Chart (T : Mesh X) (j : G n ↪ X) : Prop where
  neighbor : ∀ b y z, T b (j y) = j z → z = y + step b
  inside : ∀ b y, Interior b y → T b (j y) = j (y+step b)

def shifts (n p : ℕ) : Mesh (R n p) := fun b => Equiv.addRight (dir b)

theorem chart (h : n = a*m) (k : p = a*l) (z : R m l) :
    Chart (shifts n p) (cell h k z) :=
  ⟨fun _ _ _ he => read_step h k z he,fun _ _ hi => (inside_step h k z hi).symm⟩

def sub (h : n = a*m) (j : G n ↪ X) (z : G m) : G a ↪ X := (cell h h z).trans j

omit [DecidableEq X] [Fintype X] in
theorem Chart.sub (hj : Chart T j) (h : n = a*m) (z : G m) :
    Chart T (Polar.sub h j z) := by
  constructor
  · intro b y w he
    have ht := hj.neighbor b (cell h h z y) (cell h h z w) he
    exact read_step h h z ht.symm
  intro b y hi
  change T b (j (cell h h z y)) = j (cell h h z (y+step b))
  rw [hj.inside b _ (inner_big h z hi),inside_step h h z hi]
  rfl

omit [Fintype X] [DecidableEq X] [Fintype U] in
theorem Exclusive.sub {J : U → G n ↪ X} (hj : Exclusive J) (h : n = a*m) :
    Exclusive (fun w : U × G m => Polar.sub h (J w.1) w.2) := by
  rintro ⟨u,z⟩ ⟨v,w⟩ y y' he
  change J u (cell h h z y) = J v (cell h h w y') at he
  have hh := hj u v _ _ he
  subst v
  have hz := (tiled h h).injective (show tiled h h (z,y) = tiled h h (w,y') from
    (J u).injective he)
  exact Prod.ext rfl (Prod.mk.inj hz).1

omit [Fintype X] in
theorem Chart.patch (hj : Chart T j) : Patch T j := by
  refine ⟨hj.neighbor,fun b => ?_⟩
  let last : ZMod n := ↑(n-1)
  let atEnd (i : ZMod n) : ℝ := if i = last then 1 else 0
  have hh (y : G n) : miss T j b y ≤ atEnd (if b then y.2 else y.1) := by
    by_cases he : Interior b y
    · rw [miss,ite_eq_left (hj.inside b y he)]
      unfold atEnd; split_ifs <;> norm_num
    have hx : (if b then y.2 else y.1) = last := by
      unfold Interior Modes.rank at he
      apply ZMod.val_injective n
      rw [show last.val = n-1 from ZMod.val_natCast_of_lt (by have := NeZero.pos n; omega)]
      have hy := ZMod.val_lt y.1
      have hz := ZMod.val_lt y.2
      split <;> rename_i h <;> simp [h] at he <;> omega
    rw [hx,show atEnd last = 1 by simp [atEnd]]
    unfold miss; split <;> norm_num
  apply (sum_le_sum (fun y _ => hh y)).trans
  rw [Fintype.sum_prod_type]
  cases b <;> simp [atEnd]

end Polar
end Half
