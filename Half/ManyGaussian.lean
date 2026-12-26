module

public import Half.OneGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Simultaneous square costs by one-coordinate integration. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Mass

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J] {C c d : ℝ}
  {P : Mass Ω} {X : I → Ω → ℝ} {v : I → ℝ}


omit [Fintype I] in
theorem many (X : I → Ω → ℝ) (v k : I → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hk : ∀ i, 0 ≤ k i) (ht : ∀ i, 4*k i*v i ≤ 1/2)
    (s : Finset I) (p : Ω → ℝ)
    (h : ∀ t : I → ℝ, ∑ z, p z * Real.exp (∑ i ∈ s, t i * X i z) ≤
      Real.exp (C + ∑ i ∈ s, v i * t i ^ 2)) :
    ∑ z, p z * Real.exp (∑ i ∈ s, k i * X i z ^ 2) ≤
      Real.exp (C + ∑ i ∈ s, 4*k i*v i) := by
  induction s using Finset.induction_on generalizing C p with
  | empty => simpa using h 0
  | @insert j s hj ih =>
    have he t :
        ∑ z, p z * Real.exp (∑ i ∈ s, k i * X i z ^ 2) * Real.exp (t*X j z) ≤
        Real.exp (C + ∑ i ∈ s, 4*k i*v i) * Real.exp (v j * t^2) := by
      rw [← Real.exp_add,add_right_comm]
      simp_rw [mul_right_comm (p _) _ (Real.exp (t*X j _))]
      apply ih (p := fun z => p z * Real.exp (t*X j z))
      intro u
      have hu := h (Function.update u j t)
      simp only [sum_insert hj,Function.update_self,Real.exp_add,← mul_assoc] at hu
      simp only [Real.exp_add]
      have h₁ (z) : ∑ i ∈ s, Function.update u j t i * X i z =
          ∑ i ∈ s, u i * X i z := by
        refine sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (show i ≠ j by rintro rfl; contradiction)]
      have h₂ : ∑ i ∈ s, v i * Function.update u j t i ^ 2 =
          ∑ i ∈ s, v i * u i ^ 2 := by
        refine sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (show i ≠ j by rintro rfl; contradiction)]
      simpa only [h₁,h₂] using! hu
    have hh := Gauss.integrate (fun z => p z * Real.exp (∑ i ∈ s, k i * X i z ^ 2))
      (X j) (Real.exp_pos _).le (hv j) (hk j) (ht j) he
    simp only [sum_insert hj,Real.exp_add] at *
    simpa only [mul_assoc,mul_comm,mul_left_comm] using! hh

structure Linear (P : Mass Ω) (X : I → Ω → ℝ) (C : ℝ) (v : I → ℝ) : Prop where
  nn : ∀ i, 0 ≤ v i
  price : ∀ t : I → ℝ, P.Cost (fun z => ∑ i, t i * X i z) (C + ∑ i, v i * t i ^ 2)

theorem Linear.square (h : P.Linear X C v) (k : I → ℝ) (hk : ∀ i, 0 ≤ k i)
    (ht : ∀ i, 4*k i*v i ≤ 1/2) :
    P.Cost (fun z => ∑ i, k i * X i z ^ 2) (C + ∑ i, 4*k i*v i) :=
  many X v k h.nn hk ht univ P.val h.price

end Mass
end Half
