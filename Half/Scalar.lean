module

public import Half.Feed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Linear averages in one measurement frame. -/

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

variable {U : Type} [Fintype U]


def avg (A : Mat I ℝ) : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ i, A i i * f i
  map_add' := by intros; simp [mul_add,sum_add_distrib]
  map_smul' := by intros; simp [Finset.mul_sum,mul_left_comm]

theorem avg_read (A : Mat I ℝ) (f : I → ℝ) : read A (diagonal f) = avg A f := read_d ..

variable {A : Mat I ℝ}

omit [DecidableEq I] in
theorem Density.const (h : Density A) (c : ℝ) : avg A (fun _ => c) = c := by
  have hh : ∑ i, A i i = 1 := h.norm
  simp [avg,← Finset.sum_mul,hh]

omit [DecidableEq I] in
theorem Density.le (h : Density A) {u v : I → ℝ} (he : ∀ i, u i ≤ v i) : avg A u ≤ avg A v :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i) (h.pos.nn i)

omit [DecidableEq I] in
theorem Density.pos_avg (h : Density A) {u : I → ℝ} (he : ∀ i, 0 ≤ u i) : 0 ≤ avg A u :=
  sum_nonneg fun i _ => mul_nonneg (h.pos.nn i) (he i)

omit [DecidableEq I] in
theorem avg_mul (A : Mat I ℝ) (b : ℝ) (v : I → ℝ) :
    avg A (fun i => b * v i) = b * avg A v := map_smul (avg A) b v

omit [DecidableEq I] in
theorem avg_add (A : Mat I ℝ) (u v : I → ℝ) :
    avg A (fun i => u i + v i) = avg A u + avg A v := map_add (avg A) u v

omit [DecidableEq I] in
theorem avg_sub (A : Mat I ℝ) (u v : I → ℝ) :
    avg A (fun i => u i - v i) = avg A u - avg A v := map_sub (avg A) u v

omit [DecidableEq I] in
theorem avg_sum (A : Mat I ℝ) (u : U → I → ℝ) :
    avg A (fun i => ∑ x, u x i) = ∑ x, avg A (u x) := by
  simp only [avg,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum]
  exact sum_comm

omit [DecidableEq I] in
theorem Density.avg_bound (h : Density A) {u : I → ℝ} {c : ℝ}
    (he : ∀ i, |u i| ≤ c) : |avg A u| ≤ c := by
  rw [abs_le]
  exact ⟨(h.const _).symm.le.trans (h.le (fun i => (abs_le.mp (he i)).1)),
    (h.le (fun i => (abs_le.mp (he i)).2)).trans (h.const _).le⟩

end Polar
end Half
