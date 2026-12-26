module

public import Half.Chart
public import Half.Coarsen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local routing after embedding and the aligned low-frequency projection. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY hiding step

namespace Polar

open Matrix NormedSpace
open scoped Matrix

variable {X Y E I : Type} [Fintype X] [DecidableEq X] [Fintype Y]
  [Fintype E] [Fintype I] [DecidableEq I] {n p : ℕ} {b r : ℝ}

variable {U : Type} [Fintype U]

open Modes

variable [NeZero n] {T : Mesh X} {j : G n ↪ X} {ρ : M X} {K : ℕ}

variable {a m l : ℕ} [NeZero a] [NeZero m] [NeZero l] [NeZero p]


omit [DecidableEq X] [Fintype X] in
theorem Chart.route_sum (hj : Chart T j) {f : G n → ℝ} (hf : ∑ y, f y = 0) (v : X → ℝ) :
    ∑ b, ∑ y, route f b y * (v (j y) - v (T b (j y))) = ∑ y, f y * v (j y) := by
  rw [← route_eq hf (fun y => v (j y))]
  refine sum_congr rfl fun b _ => sum_congr rfl fun y _ => ?_
  by_cases h : Interior b y
  · rw [hj.inside b y h]
  rw [route_inside hf h,zero_mul,zero_mul]

theorem Chart.drive_route (hj : Chart T j) {f : G n → ℝ} (hf : ∑ y, f y = 0) (i : State X) :
    drive (links T) (launch j (route f)) i = test (put j f) i := by
  rw [drive_launch,test_put]
  exact hj.route_sum hf (fun x => spinValue x i)

theorem coef_route (h : n = a*m) (v : G n → ℝ) (k : G n) (t : Bool) :
    coef k t v = coef k t (coarseAt h v) + divCoef k t (routing h v) := by
  have he (z : G m) := (chart h h z).route_sum (residual_zero h v z) (φ k t)
  have hh : divCoef k t (routing h v) =
      ∑ z : G m, ∑ y, residual h v z y * φ k t (cell h h z y) := by
    unfold divCoef Modes.slope routing
    conv_lhs => arg 2; ext b; rw [tiling_sum h h]
    simp only [on_cell]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => Eq.trans ?_ (he z)
    exact sum_congr rfl fun b _ => sum_congr rfl fun y _ => mul_comm ..
  rw [hh,coef,coef,tiling_sum h h,tiling_sum h h (fun y => φ k t y * coarseAt h v y),
    ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  simp only [Modes.residual,coarseAt,on_cell,localize]
  ring

theorem projects (h : n = a*m) (hk : 512000*(a:ℝ)^2 ≤ K) : Projects n K (coarseAt h) := by
  intro v hv
  exact ⟨routing h v,coef_route h v,(routing_price h hv).trans (by
    linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg (n:ℝ))])⟩

end Polar
end Half
