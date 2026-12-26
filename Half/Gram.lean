module

public import Half.Axis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A real cone for Schwarz reflection on two equal sets of sites. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Polar

open Matrix NormedSpace
open scoped Matrix Matrix.Norms.Operator

variable {X Y E I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [Fintype I] [DecidableEq I] {n p : ℕ} {b r : ℝ}


abbrev State (X : Type) := X → Bool
abbrev M (X : Type) := Mat (State X) ℝ
abbrev Joint (X : Type) := Mat (X → Bool × Bool) ℝ

def two (A B : M X) : Joint X := duplicated false A * duplicated true B

theorem joint_mul (A B C D : M X) : two A B * two C D = two (A*C) (B*D) := by
  unfold two
  rw [map_mul,map_mul,Matrix.mul_assoc,← Matrix.mul_assoc (duplicated true B),
    ← dup_comm]
  simp only [Matrix.mul_assoc]

inductive Gram : Joint X → Joint X → Joint X → Prop
  | atom (A B : M X) : Gram (two A B) (two A A) (two B B)
  | add {A B C L R S} (h : Gram A B C) (k : Gram L R S) : Gram (A+L) (B+R) (C+S)
  | scale {A B C} (h : Gram A B C) {r : ℝ} (hr : 0 ≤ r) : Gram (r • A) (r • B) (r • C)

variable {A B C L R S : Joint X}

theorem Gram.unit : Gram (1:Joint X) 1 1 := by
  simpa only [two,map_one,mul_one] using Gram.atom (X := X) 1 1

theorem Gram.mul (h : Gram A B C) (k : Gram L R S) : Gram (A*L) (B*R) (C*S) := by
  induction h with
  | add _ _ i j => rw [add_mul,add_mul,add_mul]; exact i.add j
  | scale _ h i =>
    simp only [Matrix.smul_mul]
    exact i.scale h
  | atom a b =>
    induction k with
    | add _ _ i j => rw [mul_add,mul_add,mul_add]; exact i.add j
    | scale _ h i =>
      simp only [Matrix.mul_smul]
      exact i.scale h
    | atom l r =>
      simp only [joint_mul]
      exact .atom _ _

theorem Gram.pow (h : Gram A B C) (k : ℕ) : Gram (A^k) (B^k) (C^k) := by
  induction k with
  | zero => simp only [pow_zero]; exact .unit
  | succ k ih => simp only [pow_succ]; exact ih.mul h

theorem Gram.schwarz (h : Gram A B C) : 2*A.trace ≤ B.trace+C.trace := by
  induction h with
  | atom a b =>
    simp only [two,dup_trace]
    nlinarith [sq_nonneg (a.trace-b.trace)]
  | add _ _ i j =>
    simp only [trace_add]
    linarith
  | scale _ h i =>
    simp only [trace_smul,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left i h]

def Bridge (A B C : Joint X) : Prop :=
  ∃ F G H : ℝ → Joint X, F 0 = 1 ∧ G 0 = 1 ∧ H 0 = 1 ∧
    HasDerivAt F A 0 ∧ HasDerivAt G B 0 ∧ HasDerivAt H C 0 ∧
    ∀ t, 0 ≤ t → Gram (F t) (G t) (H t)

theorem Bridge.add (h : Bridge A B C) (k : Bridge L R S) : Bridge (A+L) (B+R) (C+S) := by
  obtain ⟨F,G,H,a,b,c,d,e,f,g⟩ := h
  obtain ⟨P,Q,T,i,j,k,l,m,n,o⟩ := k
  refine ⟨fun t => F t * P t,fun t => G t * Q t,fun t => H t * T t,by simp only [a,i,mul_one],
    by simp only [b,j,mul_one],by simp only [c,k,mul_one],?_,?_,?_,fun t h => (g t h).mul (o t h)⟩
  · simpa only [i,a,mul_one,one_mul] using! d.mul l
  · simpa only [j,b,mul_one,one_mul] using! e.mul m
  · simpa only [k,c,mul_one,one_mul] using! f.mul n

theorem Bridge.scale (h : Bridge A B C) (hr : 0 ≤ r) : Bridge (r • A) (r • B) (r • C) := by
  obtain ⟨F,G,H,a,b,c,d,e,f,g⟩ := h
  have hh : HasDerivAt (fun t => t*r) r 0 := by simpa using (hasDerivAt_id' (0:ℝ)).mul_const r
  refine ⟨fun t => F (t*r),fun t => G (t*r),fun t => H (t*r),by simp [a],
    by simp [b],by simp [c],?_,?_,?_,fun t h => g _ (mul_nonneg h hr)⟩
  exacts [(show HasDerivAt F _ (0*r) by rwa [zero_mul]).scomp (0:ℝ) hh,
    (show HasDerivAt G _ (0*r) by rwa [zero_mul]).scomp (0:ℝ) hh,
    (show HasDerivAt H _ (0*r) by rwa [zero_mul]).scomp (0:ℝ) hh]

end Polar
end Half
