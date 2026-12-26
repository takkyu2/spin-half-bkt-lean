module

public import Half.TapError
public import Half.Moves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Leading quantum correction on each bond, in the eigenvalue ±1 convention. -/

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


def siteSq (f : U → X → ℝ) (x : X) := ∑ u, f u x ^2

def budget (f : U → X → ℝ) (x y : X) := 2 * (siteSq f x + siteSq f y)

def roundoff (f : U → X → ℝ) (x y : X) (i : State X) :=
  ∑ u, (f u x * spinValue x i + f u y * spinValue y i)^2

omit [Fintype X] [DecidableEq X] in
theorem round_le (f : U → X → ℝ) (x y : X) (i : State X) :
    roundoff f x y i ≤ budget f x y := by
  simp only [roundoff,budget,siteSq,← sum_add_distrib,Finset.mul_sum]
  refine sum_le_sum fun u _ => ?_
  have h (z : X) : (f u z * spinValue z i)^2 = f u z^2 := by rw [mul_pow,val_sq,mul_one]
  nlinarith [h x,h y,sq_nonneg (f u x * spinValue x i - f u y * spinValue y i)]

def lead (v : X → ℝ) (x y : X) :=
  ((v x^2 + v y^2)/2) • flipPair x y + (v x * v y) • zz x y

theorem lead_entry (f : U → X → ℝ) (x y : X) (i j : State X) :
    (∑ u, lead (f u) x y) i j = roundoff f x y i / 2 * flipPair x y i j := by
  rw [Matrix.sum_apply,roundoff,Finset.sum_div,Finset.sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [lead,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,zz_entry,smul_eq_mul,smul_eq_mul,
    add_sq,mul_pow,mul_pow,val_sq,val_sq]
  ring

variable {x y : X} {ρ : M X}

theorem Density.flat (h : Density ρ) {A : M X} (ha : Flat A) : |read ρ A| ≤ 1 := by
  simpa [h.norm] using ha.bound (B := A) h.pos zero_le_one (by simp)

theorem bond_noise (h : Density ρ) (f : U → X → ℝ) (hxy : x ≠ y) :
    |read ρ (noise (fun u => test (f u)) (base x y)) - ∑ u, read ρ (lead (f u) x y)| ≤
      budget f x y ^2 := by
  rw [noise_base,← read_sum,← read_sub]
  refine ((flat_flip x y).bound h.pos (sq_nonneg (budget f x y)) ?_).trans (by rw [h.norm,mul_one])
  intro i j
  rw [Matrix.sub_apply,noise_entry,lead_entry,← sub_mul,abs_mul]
  by_cases hh : flipPair x y i j = 0
  · simp [hh]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  simp only [pair_change hxy hh]
  refine (cos_family (fun u => f u x * spinValue x i + f u y * spinValue y i) univ).2.trans ?_
  exact pow_le_pow_left₀ (by unfold roundoff; positivity) (round_le f x y i) 2

theorem raw_noise (h : Density ρ) (f : U → X → ℝ) (hxy : x ≠ y) :
    |read ρ (noise (fun u => test (f u)) (base x y))| ≤ budget f x y / 2 := by
  rw [noise_base]
  have hz : 0 ≤ budget f x y / 2 := by unfold budget siteSq; positivity
  refine ((flat_flip x y).bound h.pos hz ?_).trans (by rw [h.norm,mul_one])
  intro i j
  rw [noise_entry,abs_mul]
  by_cases hh : flipPair x y i j = 0
  · simp [hh]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  simp only [pair_change hxy hh]
  refine (cos_family (fun u => f u x * spinValue x i + f u y * spinValue y i) univ).1.trans ?_
  exact div_le_div_of_nonneg_right (round_le f x y i) (by norm_num)

end Polar
end Half
