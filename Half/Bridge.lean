module

public import Half.HeadToHead
public import Half.Bands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Midpoint convexity, symmetry and monotonicity from either end of the cylinder. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

open scoped Matrix
open Cylinder

namespace Cut

variable {l m b g d h i j : ℕ}


section
variable {f : ℕ → ℕ → ℝ}

theorem convex {x y z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (h : y^2 ≤ x*z) :
    2*y ≤ x+z := by
  by_contra! ht
  nlinarith only [h,sq_nonneg (x-z),pow_lt_pow_left₀ ht (add_nonneg hx hz) (by decide : 2 ≠ 0)]

theorem step_in (hs : ∀ i j, f i j = f j i)
    (hm : ∀ i j, 2 * f (i+1) (j+1) ≤ f i (j+2) + f (i+2) j)
    (i d : ℕ) : f (i+1) (i+d) ≤ f i (i+d+1) := by
  induction d using Nat.twoStepInduction generalizing i with
  | zero => exact (hs (i+1) i).le
  | one =>
    rw [show i+1+1=i+2 by omega]
    linarith only [hm i i,hs i (i+2)]
  | more d ih _ =>
    have hh := ih (i+1)
    rw [show i+1+d = i+d+1 by omega,show i+1+1 = i+2 by omega] at hh
    rw [show i+(d+2) = i+d+1+1 by omega]
    linarith only [hm i (i+d+1),hh]

theorem inward (hs : ∀ i j, f i j = f j i)
    (hm : ∀ i j, 2 * f (i+1) (j+1) ≤ f i (j+2) + f (i+2) j)
    (hi : b ≤ i) (hj : b ≤ j) : f i j ≤ f b (i+j-b) := by
  wlog h : i ≤ j
  · rw [hs,add_comm i]
    exact this hs hm hj hi (by omega)
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hi
  subst i
  clear hi
  induction u generalizing j with
  | zero => simp
  | succ u ih =>
    have hh := step_in hs hm (b+u) (j-(b+u))
    rw [Nat.add_sub_of_le (by omega)] at hh
    -- Remove one step from the displacement.
    have hm' : f (b+u) (j+1) ≤ f b ((b+u)+(j+1)-b) :=
      ih (j := j+1) (by omega) (by omega)
    exact hh.trans (hm'.trans_eq (by congr 1; omega))

end

theorem norm_decreases (c : ℝ) (p k : ℕ) (hi : b ≤ i) (hj : b ≤ j) :
    norm c p k i j ≤ norm c p k b (i+j-b) := by
  refine inward ?_ ?_ hi hj
  · intro r s
    rw [norm_cross,norm_cross,symmetry]
  intro r s
  exact convex (size_nn _) (size_nn _) (middle (bare_symm ..) _
    (show r+(r+2)=2*(r+1) by omega) (show s+(s+2)=2*(s+1) by omega))

theorem cs_cross (hc : 0 ≤ c) (x y : Coord p) (k : ℕ)
    (hi : 0 < i) (hj : 0 < j) (hd : 0 < d) (hg : 0 < g) :
    cross c k x y (i+d) (g+j) ^ 2 ≤ norm c p k i j * norm c p k d g := by
  have he := cs (window (bare p k c) (probe k x) i j) (window (bare p k c) (probe k y) d g)
  have ht : (window (bare p k c) (probe k x) i j *
      (window (bare p k c) (probe k y) d g)ᵀ).trace = cross c k x y (i+d) (g+j) := by
    simp only [window,cross,transpose_mul,transpose_pow,(bare_symm ..).eq,probe,
      diagonal_transpose,pow_add,Matrix.mul_assoc]
    rw [trace_mul_comm (bare p k c ^ j)]
    simp only [Matrix.mul_assoc]
  rw [ht] at he
  rw [← norm_eq hc x k hi hj,← norm_eq hc y k hd hg]
  exact he

end Cut


end Clock
end Half
