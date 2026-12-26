module

public import Half.Mirror
public import Half.Flips
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A diagonal mirror on the intermediate quotient of the doubled torus. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

variable {n : ℕ}

abbrev Mid (n : ℕ) := Site n × Bool
abbrev Rim (n : ℕ) := Bond n × Bool

def crossing (a : Bond n) := if a.2 then lastCoord a.1.2 else lastCoord a.1.1
def slant (n : ℕ) := cover (gridNet n n) crossing

def diagonalFold (n : ℕ) : Fold (Mid n) where
  r z := (z.1.swap,z.2)
  inside z := if z.2 then z.1.1.val < z.1.2.val else z.1.2.val < z.1.1.val
  inv z := by simp
  disjoint z := by cases z.2 <;> simp <;> omega
  either z := by
    rcases z with ⟨⟨x,y⟩,_|_⟩ <;> simp <;>
      by_cases h : x.val = y.val
    all_goals first | simp [ZMod.val_injective _ h] | omega

def swapRim (n : ℕ) : Equiv.Perm (Rim n) :=
  (swapEdge n n).prodCongr (Equiv.refl _)

theorem diagonal_match (n : ℕ) :
    Match (diagonalFold n).reflection (slant n) (slant n) := by
  refine ⟨swapRim n,?_⟩
  rintro ⟨⟨⟨x,y⟩,_|_⟩,b⟩ <;> left <;> exact ⟨rfl,rfl⟩

theorem diagonal_valid (n : ℕ) : (diagonalFold n).Valid (slant n) := by
  refine ⟨diagonal_match n,?_⟩
  rintro ⟨⟨⟨x,y⟩,d⟩,t⟩
  have hx := x.val_lt
  have hy := y.val_lt
  cases d <;> cases t <;>
    simp only [slant,cover,crossing,switchSheet,gridNet,rectTip,Fold.Allowed,diagonalFold,
      Prod.swap_prod_mk,Bool.false_eq_true,ite_false,ite_true,lastCoord,decide_eq_true_eq,
      Bool.not_true,Bool.not_false,plus_one_val] <;>
    split_ifs <;> constructor <;> intro h k <;> exfalso <;> first | contradiction | omega

theorem before (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hs : a+b ≤ side n) :
    (diagonalFold n).inside (((↑(a+b:ℕ)),(↑b)),decide (a+b = side n)) ∧
    (diagonalFold n).inside (((↑b),0),false) := by
  have ht : b < side n := by omega
  simp only [diagonalFold,decide_eq_true_eq,ZMod.val_natCast_of_lt ht,Bool.false_eq_true,
    ite_false,ZMod.val_zero,hb,and_true]
  split
  · rename_i he
    simp [he,hb]
  rw [ZMod.val_natCast_of_lt (by omega)]
  omega

end Half
