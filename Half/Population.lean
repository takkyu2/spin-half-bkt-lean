module

public import Half.Pile
public import Half.Tiers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Using the sparse event bound on the auxiliary rectangles of both orientations. -/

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


theorem Sparse.population_cost (hs : Sparse hr K k) (b : Bool) (hm : Dyad m) (hl : Dyad l)
    (um : mesh k ≤ m) (ul : mesh k ≤ l) :
    (prob hr m l (Label K)).Cost (fun z => population k b z / (mesh k:ℝ)^2)
      (shape ρ m l + m*l*Real.exp (1-rate ρ k)) := by
  have h₁ := (gap_mesh k).le.trans um
  have h₂ := (gap_mesh k).le.trans ul
  cases b
  · exact Rare.whole (@hs m l _ _ hm hl h₁ h₂) (mesh_dyad _) hm hl um ul (gap_mesh _)
  have hh := Rare.whole (@hs l m _ _ hl hm h₂ h₁) (mesh_dyad _) hl hm ul um (gap_mesh _)
  unfold Mass.Cost Mass.sumExp at *
  rw [turn_avg hr (rightAngle K),shape_symm,mul_comm (m:ℝ)]
  simpa only [Function.comp_def,population,ite_true,exchangePhoto,Equiv.apply_symm_apply,
    totalActive] using hh

theorem Sparse.population_price (hs : Sparse hr K k) (b : Bool) (hm : Dyad m) (hl : Dyad l)
    (um : mesh k ≤ m) (ul : mesh k ≤ l) (h : m = span k*(2*j)) [NeZero j]
    (u : ZMod l → ℝ) (hu : Capped u B) (hb : B*room k ≤ 1/(mesh k:ℝ)^2) :
    (prob hr m l (Label K)).Cost
      (roll h (left K) ((lens a K k b).total u))
      (shape ρ m l + m*l*Real.exp (1-rate ρ k)) := by
  apply (hs.population_cost b hm hl um ul).mono _ le_rfl
  intro z
  apply (sum_roll h b u hu z).trans
  rw [← mul_assoc,div_eq_mul_one_div,mul_comm (population _ _ _)]
  exact mul_le_mul_of_nonneg_right hb (pop_nn ..)


end Vortex

end Sheet
end Half
