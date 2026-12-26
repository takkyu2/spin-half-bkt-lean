module

public import Half.Small
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Full tilings. A step on the coarse lattice is exactly n microscopic steps. -/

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

variable {J : U → G n ↪ X} {D : ℝ}

variable {P : Mesh U} {M₀ : X → Bool}


structure Layout (T : Mesh X) (P : Mesh U) (J : U → G n ↪ X) : Prop where
  cover : Function.Bijective (fun z : U × G n => J z.1 z.2)
  charts : ∀ u, Chart T (J u)
  move : ∀ b u y, (T b)^[n] (J u y) = J (P b u) y

omit [Fintype X] [DecidableEq X] [Fintype U] [NeZero n] in
theorem Layout.sep (h : Layout T P J) : Exclusive J := by
  intro u v y z he
  exact (Prod.mk.inj (h.cover.1 (a₁ := (u,y)) (a₂ := (v,z)) he)).1

def Layout.index (h : Layout T P J) : U × G n ≃ X := Equiv.ofBijective _ h.cover

def Layout.copy (h : Layout T P J) (w : U → G n → ℝ) (x : X) :=
  w (h.index.symm x).1 (h.index.symm x).2

omit [Fintype X] [DecidableEq X] [Fintype U] [NeZero n] in
theorem Layout.copy_here (h : Layout T P J) (w : U → G n → ℝ) (u : U) (y : G n) :
    h.copy w (J u y) = w u y := by
  change h.copy w (h.index (u,y)) = _
  simp [copy]

omit [DecidableEq X] in
theorem Layout.sum (h : Layout T P J) {V : Type} [AddCommMonoid V] (f : X → V) :
    ∑ x, f x = ∑ u, ∑ y, f (J u y) := by
  rw [← Equiv.sum_comp h.index f,Fintype.sum_prod_type]
  rfl

theorem digit_add (h : n = a*m)
    (i : ZMod m) (x : ZMod a) :
    digits h (i+1,x) = digits h (i,x) + a := by
  have ha := ZMod.val_lt i
  rw [digits_def,digits_def]
  by_cases he : i.val+1 < m
  · rw [next_val i he]; push_cast; ring
  have hm : i.val + 1 = m := by omega
  have hz : i+1 = 0 := by
    simpa using congrArg (fun j : ℕ => (j:ZMod m)) hm
  rw [hz,ZMod.val_zero,mul_zero,zero_add]
  have hu : (a:ZMod n)*i.val+a = 0 := by
    have hv : a*i.val+a=n := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,hm,h]
    simpa using congrArg (fun j : ℕ => (j:ZMod n)) hv
  push_cast
  rw [add_right_comm,hu,zero_add]

theorem layout (h : n = a*m) (k : p = a*l) :
    Layout (shifts n p) (shifts m l) (cell h k) := by
  refine ⟨(tiled h k).bijective,chart h k,?_⟩
  intro b u y
  have he {N M : ℕ} (s : R N M) (t : R N M) (a : ℕ) :
      (Equiv.addRight s)^[a] t = t + a • s := by
    induction a with
    | zero => simp
    | succ a ih => rw [Function.iterate_succ_apply',ih,succ_nsmul,← add_assoc]; rfl
  unfold shifts
  rw [he]
  cases b <;> simp [dir,cell_def,Prod.add_def,Prod.smul_mk,digit_add]

end Polar
end Half
