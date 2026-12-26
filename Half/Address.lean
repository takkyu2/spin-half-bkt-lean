module

public import Half.Digits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact coarse and microscopic addresses, including the outermost row and column. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half



namespace Modes

open scoped ComplexConjugate

variable {n K : ℕ} {x : ℝ}

variable {a m l p : ℕ} [NeZero n] [NeZero a] [NeZero m] [NeZero l] [NeZero p]


abbrev R (n p : ℕ) := ZMod n × ZMod p

def tiled (h : n = a*m) (k : p = a*l) : R m l × G a ≃ R n p :=
  (Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr (digits h) (digits k))

def cell (h : n = a*m) (k : p = a*l) (z : R m l) : G a ↪ R n p :=
  ⟨fun y => tiled h k (z,y),fun _ _ he => (Prod.mk.inj ((tiled h k).injective he)).2⟩

theorem cell_def (h : n = a*m) (k : p = a*l) (z : R m l) (y : G a) :
    cell h k z y = (digits h (z.1,y.1),digits k (z.2,y.2)) := rfl

theorem tiling_sum {V : Type} [AddCommMonoid V] (h : n = a*m) (k : p = a*l)
    (f : R n p → V) :
    ∑ x, f x = ∑ z : R m l, ∑ y : G a, f (cell h k z y) := by
  rw [← Equiv.sum_comp (tiled h k) f,Fintype.sum_prod_type]
  rfl

def dir (b : Bool) : R n p := if b then (0,1) else (1,0)
def rank (b : Bool) (y : G a) : ℕ := if b then y.2.val else y.1.val

def Interior (b : Bool) (y : G a) := rank b y + 1 < a

theorem inside_step (h : n = a*m) (k : p = a*l) (z : R m l) {y : G a} {b : Bool}
    (hi : Interior b y) : cell h k z (y+step b) = cell h k z y + dir b := by
  cases b <;> simp [Interior,rank] at hi <;> simp [cell_def,step,dir,Prod.add_def,digits_next,hi]

theorem read_step (h : n = a*m) (k : p = a*l) (z : R m l) {y w : G a} {b : Bool}
    (he : cell h k z y + dir b = cell h k z w) : w = y + step b := by
  have hx := congrArg (fun x => lowDigit h x.1) he
  have hy := congrArg (fun x => lowDigit k x.2) he
  cases b <;> apply Prod.ext <;>
    simp [cell_def,dir,step,read_digits] at hx hy ⊢ <;> simp [← hx,← hy]

theorem inner_big (h : n = a*m) (z : G m) {y : G a} {b : Bool}
    (hi : Interior b y) : Interior b (cell h h z y) := by
  have he (i : ZMod m) (x : ZMod a) (hx : x.val + 1 < a) :
      (digits h (i,x)).val + 1 < n := by
    change (pack n (i,x)).val + 1 < n
    rw [pack_val h,add_assoc]
    refine lt_of_lt_of_le (Nat.add_lt_add_left hx (a*i.val)) ?_
    rw [← Nat.mul_succ]
    exact h ▸ Nat.mul_le_mul_left a (ZMod.val_lt i)
  cases b <;> simp only [Interior,rank,cell_def,Bool.false_eq_true,↓reduceIte] at hi ⊢ <;>
    exact he _ _ hi

end Modes
end Half
