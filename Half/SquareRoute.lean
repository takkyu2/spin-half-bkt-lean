module

public import Half.LineRoute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Routing a mean-zero test without using the two wrapping seams. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half



namespace Modes

open scoped ComplexConjugate

variable {n K : ℕ} {x : ℝ}

variable {a m l p : ℕ} [NeZero n] [NeZero a] [NeZero m] [NeZero l] [NeZero p]


def route (f : G a → ℝ) (b : Bool) (y : G a) :=
  if b then line (rowAvg f) y.2 else line (fun i => f (i,y.2)-rowAvg f y.2) y.1

theorem route_inside {f : G a → ℝ} (h : ∑ y, f y = 0) {b : Bool} {y : G a}
    (hy : ¬ Interior b y) : route f b y = 0 := by
  cases b
  · exact line_end (row_sum f y.2) hy
  exact line_end (col_sum h) hy

theorem route_bound {f : G a → ℝ} {M : ℝ} (h : ∀ y, |f y| ≤ M) (b : Bool) (y : G a) :
    |route f b y| ≤ 2 * a * M := by
  have hm := (abs_nonneg _).trans (h y)
  unfold route
  split
  · refine (line_bound (row_bound h) y.2).trans ?_
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hm]
  have hh (i : ZMod a) : |f (i,y.2)-rowAvg f y.2| ≤ M+M :=
    (abs_sub ..).trans (add_le_add (h _) (row_bound h _))
  refine (line_bound hh y.1).trans ?_
  linarith

theorem route_eq {f : G a → ℝ} (h : ∑ y, f y = 0) (v : G a → ℝ) :
    ∑ b, ∑ y, route f b y * (v y - v (y+step b)) = ∑ y, f y * v y := by
  rw [Fintype.sum_bool]
  have hx :
      ∑ y, route f false y * (v y - v (y+step false)) =
        ∑ y : G a, (f y - rowAvg f y.2)*v y := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,
      sum_comm (f := fun i j => (f (i,j) - rowAvg f j)*v (i,j))]
    refine sum_congr rfl fun j _ => ?_
    simpa only [route,step,Bool.false_eq_true,↓reduceIte,Prod.add_def,add_zero] using
      line_id (row_sum f j) (fun i => v (i,j))
  have hy :
      ∑ y, route f true y * (v y - v (y+step true)) =
        ∑ y : G a, rowAvg f y.2 * v y := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    simpa only [route,step,↓reduceIte,Prod.add_def,add_zero] using
      line_id (col_sum h) (fun j => v (i,j))
  rw [hx,hy,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem route_price {f : G a → ℝ} {M : ℝ} (h : ∀ y, |f y| ≤ M) :
    ∑ b, ∑ y, route f b y ^2 ≤ 8 * (a:ℝ)^4 * M^2 := by
  calc
    _ ≤ ∑ _ : Bool, ∑ _ : G a, (2*a*M)^2 := by
      exact sum_le_sum fun b _ => sum_le_sum fun y _ => by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (route_bound h b y) 2
    _ = _ := by
      simp only [sum_const,card_univ,card,nsmul_eq_mul,Fintype.card_bool,Nat.cast_ofNat,Nat.cast_pow]
      ring

end Modes
end Half
