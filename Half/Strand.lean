module

public import Half.RealLabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Open local operators and the corresponding pure tensors. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Arcs

open Matrix

variable {Ω Λ X : Type} [Fintype X] [DecidableEq X]


variable {V : Set (Ω → Vec)} {W : Set (Λ → Vec)}

theorem Open.pull {σ : Λ → Ω} {f} (h : Open V f) (e : Extends σ V W) :
    Open W (fun p => f (σ p)) := by
  have P {x} (k : Line V x) : Line W (fun p => x (σ p)) := by
    cases k with
    | a h => exact .a (e _ h)
    | b i => exact .b i
  induction h with
  | unit => exact .unit
  | rank h k => exact .rank (P h) (P k)
  | add _ _ i j => exact i.add j
  | scale h _ i => exact i.scale (h.pull e)

def Local (f : Fold X) (V : Set (Ω → Vec)) (x : X) (A : Ω → PairMat 0) :=
  if f.inside x then Open V (fun p => change (A p))
  else ∃ T, (∀ i j, RealNN (T i j)) ∧ ∀ p, A p = T

variable {f : Fold X} {x : X} {A B : Ω → PairMat 0}

omit [Fintype X] [DecidableEq X] in
theorem Local.pull {σ : Λ → Ω} (h : Local f V x A) (e : Extends σ V W) :
    Local f W x (fun p => A (σ p)) := by
  unfold Local at *
  split at h <;> simp only [*,ite_true,ite_false]
  · exact h.pull e
  obtain ⟨T,hT,he⟩ := h
  exact ⟨T,hT,fun p => he _⟩

omit [Fintype X] [DecidableEq X] in
theorem Local.unit : Local f V x (fun _ => 1) := by
  unfold Local
  split
  · simpa only [change,map_one,mul_one,mix_inv] using (Open.unit (V := V))
  refine ⟨1,fun i j => ?_,fun _ => rfl⟩
  rw [Matrix.one_apply]
  split
  · exact ⟨1,by norm_num,by norm_num⟩
  exact ⟨0,by norm_num,by norm_num⟩

omit [Fintype X] [DecidableEq X] in
theorem Local.mul (h : Local f V x A) (k : Local f V x B) :
    Local f V x (fun p => A p * B p) := by
  unfold Local at *
  by_cases hx : f.inside x <;> simp only [hx,ite_true,ite_false] at h k ⊢
  · simpa only [change_mul] using h.mul k
  obtain ⟨T,hT,he⟩ := h
  obtain ⟨U,hU,hg⟩ := k
  refine ⟨T*U,fun i j => ?_,fun p => by rw [he,hg]⟩
  rw [Matrix.mul_apply]
  exact realNN_sum fun r _ => (hT i r).mul (hU r j)

omit [Fintype X] [DecidableEq X] in
theorem Local.tr (h : Local f V x A) : Good V (fun p => (A p).trace) := by
  unfold Local at h
  split at h
  · simpa only [change_trace] using h.tr
  obtain ⟨T,hT,he⟩ := h
  simp only [he]
  exact .num (realNN_sum (f := fun i => T i i) fun i _ => hT i i)

abbrev Big (X : Type) := Mat (Fold.Aux X) ℂ

def Pure (f : Fold X) (V : Set (Ω → Vec)) (A : Ω → Big X) :=
  ∃ F : X → Ω → PairMat 0, (∀ x, Local f V x (F x)) ∧ ∀ p, A p = tensor (fun x => F x p)

theorem single (h : Local f V x A) : Pure f V (fun p => atSlot x (A p)) := by
  refine ⟨fun y p => here x (A p) y,fun y => ?_,fun _ => rfl⟩
  by_cases he : y = x
  · simpa only [here,he,ite_true]
  simpa only [here,he,ite_false] using (Local.unit (f := f) (V := V) (x := y))

omit [DecidableEq X] in
theorem Pure.unit : Pure f V (fun _ => 1) :=
  ⟨fun _ _ => 1,fun _ => Local.unit,fun _ => tensor_one.symm⟩

variable {M N : Ω → Big X}

theorem Pure.mul (h : Pure f V M) (k : Pure f V N) :
    Pure f V (fun p => M p * N p) := by
  obtain ⟨F,hF,h⟩ := h
  obtain ⟨G,hG,k⟩ := k
  exact ⟨fun x p => F x p * G x p,fun x => (hF x).mul (hG x),
    fun p => by simp only [h,k,tensor_mul]⟩

omit [DecidableEq X] in
theorem Pure.pull {σ : Λ → Ω} (h : Pure f V M) (e : Extends σ V W) :
    Pure f W (fun p => M (σ p)) := by
  obtain ⟨F,hF,h⟩ := h
  exact ⟨fun x p => F x (σ p),fun x => (hF x).pull e,fun p => h _⟩

theorem Pure.tr (h : Pure f V M) : Good V (fun p => (M p).trace) := by
  obtain ⟨F,hF,h⟩ := h
  simp only [h,tensor_trace]
  generalize (univ : Finset X) = s
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact .one _
  | @insert x s hx ih =>
    simp only [prod_insert hx]
    exact (hF x).tr.mul ih

end Arcs
end Half
