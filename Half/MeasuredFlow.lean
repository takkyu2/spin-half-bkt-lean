module

public import Half.MaskedLaw
public import Half.Gaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The Gaussian source and the scalar linear form measured at one time. -/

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


def drive (g : Net E X) (v : E → ℝ) (i : State X) :=
  ∑ e, v e * (spinValue (g e false) i - spinValue (g e true) i)

theorem linear_diag (g : Net E X) (v : E → ℝ) : linear g v = diagonal (drive g v) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [linear,spin_d,Matrix.sum_apply,drive]
  simp [linear,spin_d,Matrix.sum_apply,diagonal_apply_ne _ h]

variable {g : Net E X} {D : ℝ} {ρ : M X} {A : Mat I ℝ}

omit [DecidableEq I] in
theorem read_add (A B C : Mat I ℝ) : read A (B+C) = read A B + read A C := by
  simp [read,mul_add]

omit [DecidableEq I] in
theorem read_sub (A B C : Mat I ℝ) : read A (B-C) = read A B - read A C := by
  simp [read,mul_sub]

omit [DecidableEq I] in
theorem read_smul (A B : Mat I ℝ) (r : ℝ) : read A (r • B) = r * read A B := by
  simp [read]

omit [DecidableEq I] in
theorem read_sum (A : Mat I ℝ) (f : E → Mat I ℝ) : read A (∑ e, f e) = ∑ e, read A (f e) := by
  simp [read,Finset.mul_sum]

theorem Density.one (h : Density A) : read A 1 = 1 := by rw [read,mul_one,h.norm]

theorem Density.mono (h : Density A) {u v : I → ℝ} (he : ∀ i, u i ≤ v i) :
    read A (diagonal u) ≤ read A (diagonal v) := by
  rw [read_d,read_d]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i) (h.pos.nn i)

theorem Available.linear_bound (h : Available (exchange g) r D ρ) (hd : Dom g r) (v : E → ℝ) :
    r * read ρ (diagonal (drive g v)) ≤ r * cost v + D := by
  have hp : Play (exchange g) r (fun _ : Unit => 1) (fun _ => raw g v) :=
    ⟨by simp, fun _ => small_orth (by simp),fun _ => raw_symm g v,fun _ => hd v⟩
  have ht := h.le hp
  simp only [gain,Fintype.sum_unique,transpose_one,one_mul,mul_one,raw_split,linear_diag,
    read_sub,read_add,read_smul,h.toDensity.one,Fintype.card_unit,Nat.cast_one,Real.log_one] at ht
  linarith

def ramp (u : I → ℝ) (t : ℝ) (i : I) := min 0 (u i - t)

theorem Density.ramp (h : Density A) (u : I → ℝ) (r t : ℝ) :
    read A (diagonal (Polar.ramp (fun i => r * u i) t)) ≤ r * read A (diagonal u) - t := by
  have hs : ∑ i, A i i = 1 := h.norm
  rw [read_d,read_d,Finset.mul_sum,show t = ∑ i, A i i * t by rw [← Finset.sum_mul,hs,one_mul],
    ← sum_sub_distrib]
  simp only [← Finset.sum_mul,hs,one_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm r,← mul_sub]
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) (h.pos.nn _)

end Polar
end Half
