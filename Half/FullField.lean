module

public import Half.MixSeries
public import Half.SeriesBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! The corrected angle inherits a quadratic pressure estimate uniformly in the number of layers. -/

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


theorem test_series {Ω I : Type} [Fintype I] {Y X : Ω → I → ℝ}
    {F : ℕ → Ω → I → ℝ} (u : I → ℝ) (z : Ω)
    (he : ∀ i, Y z i = X z i - 4*∑ k ∈ range n, F k z i) :
    test Y u z = test X u z + ∑ k ∈ range n, -4*test (F k) u z := by
  simp only [test,he,mul_sub,mul_sum,sum_sub_distrib]
  rw [sum_comm (s:=univ) (t:=range n),sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by ring

theorem tally_price (hr : Ready ρ a) (hc : cold ρ a) (he : Large a n m l)
    (hs : ∀ k < n, Sparse hr K k) (b : Bool) :
    Tame (prob hr m l (Label K)) (tally n b) (limitSize n) (shape ρ m l) (1/10^200) := by
  intro u hu
  let C := (1/10^200)*power u+shape ρ m l
  have hC : 0 ≤ C := add_nonneg (mul_nonneg (by positivity) (power_nn _)) (shape_nn hr.nn ..)
  have h₀ := (angle_tame hr K hc he b).scaled 2 hu (limit_angle _)
  let F (k : ℕ) (z : Photo a K m l) := -4*test (response k b) u z
  have ht := combine (p:=prob hr m l (Label K)) n (Y:=test (tally n b) u)
    (X:=test (angleAt b) u) (F:=F) (fun k => (tier k:ℝ))
    (fun _ => by positivity) (tiers_sum n) hC (B:=0) (by
      refine h₀.mono (fun z => (test_smul _ _ _ _).symm.le) ?_
      unfold C
      linarith [power_nn u]) (by
      intro k hk
      have hh := (Sparse.tame (@hs k hk) hc (he.down hk.le) b).scaled _ hu (limit_layer hk.le)
      refine hh.mono (fun z => ?_) ?_
      · rw [test_smul]; dsimp [F]; exact le_of_eq (by ring)
      rw [add_zero,← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right (series_fee hc _) (power_nn u)) le_rfl)
    (fun z => test_series (F:=fun k => response k b) u z (fun i => tally_sum z i n b))
  rwa [mul_zero,add_zero] at ht


end Vortex

end Sheet
end Half
