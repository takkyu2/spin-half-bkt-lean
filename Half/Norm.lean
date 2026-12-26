module

public import Half.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The large-power test for a finite real transfer operator. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Form

open Matrix
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {A B T : Mat I ℝ}
  {x y s t r c d : ℝ} {u v w z : I → ℝ} {m n : ℕ}


omit [DecidableEq I] in
theorem left (A : Mat I ℝ) : Polar.Square (A * Aᵀ) := ⟨_,rfl⟩

def leftFrame (A : Mat I ℝ) := frame (left A).symm

omit [DecidableEq I] in
theorem length (A : Mat I ℝ) (u : I → ℝ) :
    size (Aᵀ *ᵥ u) = read u (A*Aᵀ) u := by
  rw [read,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
  rfl

theorem left_bound (f : Frame (A * Aᵀ)) (hc : 0 < c)
    (h : ∀ i, f.eig i ≤ c^2) : Bdd A c := by
  suffices hh : Bdd Aᵀ c by simpa using hh.tr
  apply bound hc
  intro u
  rw [length,← pow_one (A*Aᵀ),f.ray,← f.expand u,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [pow_one,mul_comm]
  exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

def moment (A : Mat I ℝ) (n : ℕ) := ((A*Aᵀ)^n).trace

theorem sufficient (hc : 0 < c) (hn : n ≠ 0) (h : moment A n ≤ (c^2)^n) : Bdd A c := by
  let f := leftFrame A
  apply left_bound f hc
  intro i
  apply le_of_not_gt
  intro hi
  unfold moment at h
  rw [f.tr] at h
  exact (pow_lt_pow_left₀ hi (sq_nonneg _) hn).not_ge
    ((single_le_sum (s := univ) (f := fun i => f.eig i ^ n)
      (fun j _ => pow_nonneg (f.positive (left A) j) n) (mem_univ i)).trans h)

theorem Bdd.higher (h : Bdd A c) (hc : 0 < c) (n m : ℕ) :
    moment A (n+m) ≤ (c^2)^n * moment A m := by
  let f := leftFrame A
  have hf : Bdd (A*Aᵀ) (c^2) := by rw [sq]; exact h.prod h.tr hc hc
  unfold moment
  rw [f.tr,f.tr,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [pow_add]
  have he := f.positive (left A) i
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he (f.upper hf i) _) (pow_nonneg he _)

end Form
end Half
