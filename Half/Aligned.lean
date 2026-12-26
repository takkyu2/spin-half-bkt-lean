module

public import Half.TwistedCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Microscopic twisted partition function estimate for rectangles aligned with the terminal scale. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


open Phase
variable {m l a K k n j r s t : ℕ} {x y z : P} {b c : Bool}


variable [NeZero a] [NeZero m] [NeZero l] {w v : ℕ} [NeZero w] [NeZero v]

set_option synthInstance.maxSize 512


set_option exponentiation.threshold 5000

variable {ρ C D B : ℝ} {hr : Ready ρ a}


variable {ι : Type} [Fintype ι] {f : ι → Sites m l} {i u : Sites m l}


open Scene (reach)
variable {p : ℕ} {q : ℝ}


variable {M : ℕ}


open Real

theorem two_cases {Ω : Type} [Fintype Ω] (P : Mass Ω) (A : Ω → Prop) :
    ∑ z, P.val z = P.chance A + P.chance (fun z => ¬ A z) := by
  rw [Mass.chance,Mass.chance,Mass.avg,Mass.avg,← sum_add_distrib]
  exact sum_congr rfl fun z _ => by by_cases hz : A z <;> simp [Mass.bit,hz]

theorem exp_slack {x y : ℝ} (h : x+2 ≤ y) : 3*exp x ≤ exp y := by
  have hh : 3 ≤ exp 2 := by linarith [add_one_le_exp 2]
  refine le_trans (mul_le_mul_of_nonneg_right hh (exp_pos _).le) ?_
  rw [← exp_add,exp_le_exp]; linarith

theorem Stage.aligned_ratio (H : Stage ρ a n m l p) (hr : Ready ρ a) (hc : cold ρ a) :
    boxZ 0 (2*ρ) (dim a m) p (π/2) 0 / freeZ 0 (2*ρ) (dim a m) p ≤
      exp (-(ρ/10^174)) := by
  let K := 2^n
  have he := total_law (U:=Label K) hr H.fits m true
  rw [Polar.angle,ite_eq_left rfl,two_cases _ (broken n)] at he
  rw [← he]
  have h₁ := H.breaks hr hc (show 2^n ≤ K from le_rfl)
  have h₂ := H.intact_bound hr hc (show 2^n ≤ K from le_rfl)
  have h₃ : exp (-ρ) ≤ exp (-(4*ρ/10^174)) := exp_le_exp.mpr (by linarith only [hc.pos])
  exact le_trans (by linarith only [h₁,h₂,h₃])
    (exp_slack (x:=-(4*ρ/10^174)) (by linarith only [seed_large hc]))


end Vortex

end Sheet
end Half
