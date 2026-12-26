module

public import Half.Contract
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rank-one calculus in the two-leg basis of QXY.Bell. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Arcs

open Matrix

variable {Ω Λ X : Type} [Fintype X] [DecidableEq X]


open scoped Matrix
abbrev Ket := Color → ℂ
abbrev Four := Mat Color ℂ

def aVec (v : Vec) : Ket := fun x => if x.2 = !x.1 then v x.1 else 0
def bVec (b : Bool) : Ket := fun x => if x = legB b then 1 else 0

inductive Line (V : Set (Ω → Vec)) : (Ω → Ket) → Prop
  | a {v} (h : v ∈ V) : Line V (fun p => aVec (v p))
  | b (i) : Line V (fun _ => bVec i)

variable {V : Set (Ω → Vec)}

theorem Line.dotP {x y} (h : Line V x) (k : Line V y) :
    Good V (fun p => x p ⬝ᵥ y p) := by
  cases h with
  | a h =>
    cases k with
    | a k =>
      convert Good.pair h k using 1
      funext p
      simp [dotProduct,Fintype.sum_prod_type,aVec,dot,add_comm]
    | b j =>
      cases j <;> simpa [dotProduct,Fintype.sum_prod_type,Fintype.sum_bool,aVec,bVec,legB]
        using Good.zero V
  | b i =>
    cases k with
    | a k =>
      cases i <;> simpa [dotProduct,Fintype.sum_prod_type,Fintype.sum_bool,aVec,bVec,legB]
        using Good.zero V
    | b j =>
      cases i <;> cases j <;>
        simp [dotProduct,Fintype.sum_prod_type,bVec,legB,Good.zero,Good.one]

inductive Open (V : Set (Ω → Vec)) : (Ω → Four) → Prop
  | unit : Open V (fun _ => 1)
  | rank {x y} (h : Line V x) (k : Line V y) : Open V (fun p => vecMulVec (x p) (y p))
  | add {f g} (h : Open V f) (k : Open V g) : Open V (fun p => f p + g p)
  | scale {f c} (h : Good V c) (k : Open V f) : Open V (fun p => c p • f p)

theorem Open.mul {f g} (h : Open V f) (k : Open V g) :
    Open V (fun p => f p * g p) := by
  induction h with
  | unit => simpa
  | add _ _ i j => simpa only [add_mul] using i.add j
  | scale a _ i => simpa only [Matrix.smul_mul] using i.scale a
  | rank a b =>
    induction k with
    | unit => simpa using Open.rank a b
    | add _ _ i j => simpa only [mul_add] using i.add j
    | scale c _ i => simpa only [Matrix.mul_smul] using i.scale c
    | rank c d =>
      convert (Open.rank a d).scale (b.dotP c) using 1
      funext p
      rw [vecMulVec_mul_vecMulVec]
      ext i j
      simp

theorem Open.tr {f} (h : Open V f) : Good V (fun p => (f p).trace) := by
  induction h with
  | unit =>
    simp only [trace_one]
    exact .num ⟨4,by norm_num,by simp⟩
  | rank a b => simpa only [trace_vecMulVec] using a.dotP b
  | add _ _ i j => simpa only [trace_add] using i.add j
  | scale a _ i => simpa only [trace_smul,smul_eq_mul] using a.mul i

def switch (b : Bool) (v : Vec) : Four :=
  (2:ℂ) • vecMulVec (aVec v) (bVec b) + vecMulVec (bVec (!b)) (aVec v)

theorem switch_basis (b i : Bool) :
    switch b (basis i) = complexify (mixEdge (i,b)) := by
  apply color_ext
  intro x y u w
  cases b <;> cases i <;> cases x <;> cases y <;> cases u <;> cases w <;>
    norm_num [switch,vecMulVec_apply,aVec,bVec,basis,legB,legA,complexify_apply,mixEdge]

end Arcs
end Half
