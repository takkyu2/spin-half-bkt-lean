module

public import QXY.Tick
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The real coefficient version of the tick lemma. Adapted from QXY.Tick. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet

open Matrix
open scoped Matrix.Norms.Operator

variable {D X I : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype I]

def tickWeight (r : X → I → ℝ) (x : X) (i : Option I) (t : ℝ) : ℝ :=
  match i with
  | none => 1
  | some j => t • r x j

def tickSlope (r : X → I → ℝ) (x : X) (i : Option I) : ℝ :=
  match i with
  | none => 0
  | some j => r x j

def gas (r : X → I → ℝ) (A : (X → Option I) → Mat D ℝ) (t : ℝ) :=
  ∑ a, (∏ x, tickWeight r x (a x) t) • A a

omit [Fintype X] [DecidableEq X] [Fintype I] in
theorem tick_deriv (r : X → I → ℝ) (x : X) (i : Option I) :
    HasDerivAt (tickWeight r x i) (tickSlope r x i) 0 := by
  cases i
  · exact hasDerivAt_const _ _
  · simpa only [one_smul] using! (hasDerivAt_id' (0:ℝ)).smul_const (r x _)

omit [Fintype D] [DecidableEq D] in
theorem gas_zero (r : X → I → ℝ) (A : (X → Option I) → Mat D ℝ) :
    gas r A 0 = A (fun _ => none) := by
  rw [gas,sum_eq_single_of_mem (fun _ => none) (mem_univ _)]
  · simp [tickWeight]
  intro a _ ha
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ha
  rw [prod_eq_zero (mem_univ x),zero_smul]
  cases h : a x with
  | none => exact (hx h).elim
  | some i => simp [tickWeight]

omit [Fintype D] [DecidableEq D] in
theorem tick_sum (r : X → I → ℝ) (A : (X → Option I) → Mat D ℝ) (x : X) :
    ∑ a : X → Option I, ((∏ y ∈ univ.erase x, tickWeight r y (a y) 0) • tickSlope r x (a x)) • A a =
      ∑ i, r x i • A (picked x i) := by
  let f (i : Option I) := Function.update (fun _ => none) x i
  have hf : Function.Injective f := by
    intro a b h
    simpa [f] using congrFun h x
  rw [← sum_subset (subset_univ (univ.image f)),sum_image hf.injOn,Fintype.sum_option]
  · have hp (i : Option I) : (∏ y ∈ univ.erase x, tickWeight r y (f i y) 0) = 1 :=
      prod_eq_one fun y hy => by simp [f,(mem_erase.mp hy).1,tickWeight]
    simp only [hp,one_smul, show ∀ i, f i x = i from fun i => Function.update_self ..,
      tickSlope,zero_smul,zero_add]
    refine sum_congr rfl fun i _ => ?_
    have he : f (some i) = picked x i := by funext y; by_cases h : y = x <;> simp [f,picked,h]
    rw [he]
  intro a _ ha
  have hn : a ≠ f (a x) := fun e => ha (e.symm ▸ mem_image_of_mem f (mem_univ (a x)))
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hn
  have h : y ≠ x := by rintro rfl; simp [f] at hy
  rw [prod_eq_zero (mem_erase.mpr ⟨h,mem_univ _⟩),zero_smul,zero_smul]
  cases e : a y <;> simp_all only [f,Function.update_of_ne h,tickWeight,zero_smul,ne_eq,not_true_eq_false]

omit [DecidableEq D] in
theorem deriv_gas (r : X → I → ℝ) (A : (X → Option I) → Mat D ℝ) :
    HasDerivAt (gas r A) (∑ x, ∑ i, r x i • A (picked x i)) 0 := by
  have he := HasDerivAt.fun_sum (u := univ) (fun (a : X → Option I) _ =>
    (HasDerivAt.fun_finsetProd (u := univ) (fun x _ => tick_deriv r x (a x))).smul_const (A a))
  simp only [Finset.sum_smul] at he
  rw [sum_comm] at he
  simp_rw [tick_sum] at he
  exact he

end Sheet
end Half
