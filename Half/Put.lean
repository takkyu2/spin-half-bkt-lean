module

public import Half.Weak
public import Half.ModeTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Placement of site and bond tests on disjoint sets of vertices. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Polar

open Matrix NormedSpace
open scoped Matrix

variable {X Y E I : Type} [Fintype X] [DecidableEq X] [Fintype Y]
  [Fintype E] [Fintype I] [DecidableEq I] {n p : ℕ} {b r : ℝ}

variable {U : Type} [Fintype U]

open Modes


def put (j : Y ↪ X) (v : Y → ℝ) (x : X) := ∑ y, if j y = x then v y else 0

omit [Fintype X] in
@[simp] theorem put_here (j : Y ↪ X) (v : Y → ℝ) (y : Y) :
    put j v (j y) = v y := by simp [put,j.injective.eq_iff]

omit [Fintype X] in
theorem put_out {j : Y ↪ X} (v : Y → ℝ) {x : X} (h : ∀ y, j y ≠ x) :
    put j v x = 0 := by simp [put,h]

omit [Fintype X] in
theorem put_support {j : Y ↪ X} {v : Y → ℝ} {x : X} (h : put j v x ≠ 0) :
    ∃ y, j y = x := by
  by_contra! he
  exact h (put_out v he)

theorem put_sum (j : Y ↪ X) (v : Y → ℝ) (w : X → ℝ) :
    ∑ x, put j v x * w x = ∑ y, v y * w (j y) := by
  simp only [put,Finset.sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem put_sq (j : Y ↪ X) (v : Y → ℝ) (w : X → ℝ) :
    ∑ x, put j v x ^2 * w x = ∑ y, v y^2 * w (j y) := by
  simp only [sq,mul_assoc]
  rw [put_sum j v (fun x => put j v x * w x)]
  simp [put_here]

theorem put_norm (j : Y ↪ X) (v : Y → ℝ) :
    ∑ x, put j v x ^2 = ∑ y, v y^2 := by simpa using put_sq j v (fun _ => 1)

def Exclusive (j : U → Y ↪ X) : Prop := ∀ u w y z, j u y = j w z → u = w

omit [Fintype X] in
theorem Exclusive.single {j : U → Y ↪ X} (h : Exclusive j) (v : U → Y → ℝ) (x : X)
    {L : ℝ} (hl : ∀ u y, |v u y| ≤ L) : siteSq (fun u => put (j u) (v u)) x ≤ L^2 := by
  by_cases hx : ∃ u y, j u y = x
  · obtain ⟨u,y,rfl⟩ := hx
    rw [siteSq,sum_eq_single u]
    · rw [put_here]
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hl u y) 2
    · intro w _ hw
      rw [put_out _ (fun z he => hw (h w u z y he)),zero_pow (by decide : 2 ≠ 0)]
    simp
  push Not at hx
  have hz (u : U) := put_out (v u) (hx u)
  simpa only [siteSq,hz,zero_pow (by decide : 2 ≠ 0),sum_const_zero] using sq_nonneg L

theorem placed_norm (j : U → Y ↪ X) (v : U → Y → ℝ) :
    weightSq (fun u => put (j u) (v u)) = ∑ u, ∑ y, v u y ^2 := by
  unfold weightSq siteSq
  rw [sum_comm]
  simp only [put_norm]

end Polar
end Half
