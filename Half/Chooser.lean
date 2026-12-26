module

public import Half.CutPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Only a finite family of tests is needed at a fixed volume, independently of the number of ticks. -/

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


variable {r : ℕ}

def adjust (r : ℕ) (v : ℝ) := if |v| ≤ r then v/r else 0

def choice (h r : ℕ) (v : List (Ribbon p k)) (y : Coord p) :=
  adjust r (raw h v y)

theorem adjust_le (hr : 0 < r) (v : ℝ) : |adjust r v| ≤ 1 := by
  unfold adjust
  split
  · rwa [abs_div,abs_of_pos (by positivity : 0 < (r:ℝ)),div_le_one (by positivity)]
  norm_num

theorem uniform (hc : 0 ≤ c) (hh : 0 < h) (hr : 0 < r) (p : ℕ) :
    ∀ᶠ k in atTop, ∀ v : List (Ribbon p k),
      size2 (sumPaths (2*h) c (income (k := k) c h (choice h r v))) ≤ limitSq c p h (2*h) := by
  let s := Set.Icc (-(r:ℤ)) (r:ℤ)
  let U := {f : Coord p → ℤ | ∀ y, f y ∈ s}
  have hu : U.Finite := Set.Finite.pi' (fun _ => Set.finite_Icc _ _)
  have ha : ∀ᶠ k in atTop, ∀ f ∈ U, size2 (sumPaths (2*h) c
      (income (k := k) c h (fun y => adjust r (f y)))) ≤ limitSq c p h (2*h) :=
    (eventually_all_finite hu).mpr fun _ _ => income_price hc hh fun _ => adjust_le hr _
  filter_upwards [ha] with k hk
  intro v
  let f (y) := if |raw h v y| ≤ (r:ℤ) then raw h v y else 0
  have hf : f ∈ U := by
    intro y
    unfold f
    split
    · exact abs_le.mp (by assumption)
    exact ⟨by simp,by simp⟩
  have he : choice h r v = fun y => adjust r (f y) := by
    funext y
    by_cases he : |raw h v y| ≤ (r:ℤ)
    · simp only [choice,f,he,ite_true]
    have he' : ¬ |(raw h v y : ℝ)| ≤ (r:ℝ) := by exact_mod_cast he
    simp [choice,f,he,adjust,he']
  rw [he]; exact hk f hf

def wager (c : ℝ) (h r : ℕ) (u v : ℝ) :=
  adjust r v * u - c * h * adjust r v ^ 2

def exposure (c : ℝ) (h r : ℕ) (a : Web n p k) :=
  ∑ y, wager c h r (sample 0 h a y) (sample (2*h+2*h) h a y)

theorem joint_law (hc : 0 ≤ c) (hn : side n = 2*h+2*h+2*h+d) (r p k : ℕ) :
    total c n p k (fun a => Real.exp (exposure c h r a)) =
      ∑ v : Fin (2*h) → Ribbon p k,
        (sumPaths (2*h) c (income c h (choice h r (List.ofFn v))) * bare p k c ^ (2*h) *
          path c (List.ofFn v) * bare p k c ^ d).trace := by
  rw [← frozen hc (fun u v => income c h (choice h r v) u) hn]
  congr 1
  funext a
  rw [exposure,income,penalty,Finset.mul_sum,← sum_sub_distrib]
  simp only [wager,choice,read_clip (show 0+2*h ≤ side n by omega),
    read_clip (show 2*h+2*h+2*h ≤ side n by omega)]

theorem four_bounds (hc : 0 ≤ c) (hn : side n = 2*h+2*h+2*h+d) (p : ℕ) :
    limitSq c p h (2*h) * (limitSq c p h (2*h) * limitSq c p h d * limitSq c p h (2*h)) ≤
      (toll c p h ^ 2 * freeZ 0 c n p)^2 := by
  refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _)
    (pow_pos (bulk_pos hc p) _).le) (mul_le_mul_of_nonneg_left (Cylinder.floor hc n p)
      (sq_nonneg (toll c p h))) 2)
  rw [hn]
  simp only [limitSq,pow_add,pow_mul]
  exact le_of_eq (by ring)

end Cut


end Clock
end Half
