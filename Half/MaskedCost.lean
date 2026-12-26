module

public import Half.Mask
public import Half.FilterCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Axis independent bound for the price of a local change of measure. -/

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


def Move (x y : X) (i j : State X) := ∀ z : X, z ≠ x → z ≠ y → i z = j z

theorem moves {x y : X} {i j : State X} {a b : Bool}
    (h : (s x a * s y b) i j ≠ 0) : Move x y i j := by
  rw [Matrix.mul_apply] at h
  obtain ⟨l,_,hl⟩ := exists_ne_zero_of_sum_ne_zero h
  simp only [s,slot_apply,mul_ne_zero_iff] at hl
  obtain ⟨hl,hr⟩ := hl
  split at hl <;> [skip; contradiction]
  split at hr <;> [skip; contradiction]
  rename_i hx hy
  exact fun z he hf => (hx z he).trans (hy z hf)

def Lips (g : Net E X) (f : State X → ℝ) (a : E → ℝ) :=
  (∀ e, a e ≤ 1) ∧ ∀ e i j, Move (g e false) (g e true) i j → |f i - f j| ≤ a e

def price (a : E → ℝ) := 2 * ∑ e, a e ^ 2

variable {m : X → Bool} {g : Net E X} {f : State X → ℝ} {a : E → ℝ}

theorem mask_symm (g : Net E X) (m : X → Bool) : (mask m (exchange g)).IsSymm := by
  rw [IsSymm,mask_transpose,(exchange_symm g).eq]

theorem Lips.est (h : Lips g f a) (m : X → Bool) (r : ℝ) :
    penalty (mask m (exchange g)) (screen f) r ≤
      price a * (sandwich (screen f) (exp (r • mask m (exchange g)))).trace := by
  let B (z : E × Bool) := s (g z.1 false) (z.2 ^^ m (g z.1 false)) *
    s (g z.1 true) (z.2 ^^ m (g z.1 true))
  have he : mask m (exchange g) = ∑ z, B z := by
    simp only [exchange,base,map_sum,map_add,map_mul,mask_s,Fintype.sum_prod_type,
      Fintype.sum_bool,B]
    exact sum_congr rfl fun _ _ => add_comm ..
  rw [show price a = ∑ z : E × Bool, a z.1 ^2 by
    simp [price,Fintype.sum_prod_type,two_mul,sum_add_distrib]]
  exact penalty_bound (mask_symm g m) B he (fun _ => (flat_s ..).mul (flat_s ..))
    (fun z => a z.1) (fun z => h.1 z.1) (fun z i j hij => h.2 z.1 i j (moves hij)) r

theorem mask_false (A : M X) : mask (fun _ => false) A = A := by
  have he : basisChange (fun _ : X => false) = 1 := by
    simp only [basisChange,selector,Bool.false_eq_true,↓reduceIte,tensor_one]
  rw [mask,into_def,he,one_mul,mul_one]

end Polar
end Half
