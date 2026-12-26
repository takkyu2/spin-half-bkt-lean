module

public import Half.CrossTerm
public import Half.SmallMomentum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Exponential spin correlations give quadratic suppression of the transverse response above its zero mode. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Kubo

open Matrix NormedSpace
open scoped Matrix.Norms.Operator
variable {n k : ℕ} {b c q r : ℝ}


theorem gamma_bound (hc : 0 ≤ c) (x y : Coord n) (hx : 0 < rad x)
    {M : ℝ} (hf : Far 0 n c (radius x y) M) :
    |Clock.gamma c n n x y| ≤ (c*(timeCost 0 c * M))^2 := by
  obtain ⟨h₁,h₂⟩ := current_bound x y hc hf
  have he := kubo_pair c _ _ (disjoint x y hx)
  rw [force_one,force_one] at he
  unfold Clock.gamma
  apply le_of_mul_le_mul_right _ (part_pos 0 n c)
  rw [← abs_of_pos (part_pos 0 n c),← abs_mul,abs_of_pos (part_pos 0 n c)]
  rw [abs_le] at h₁ h₂ ⊢
  unfold j rise at h₁ h₂
  constructor <;> linarith only [he,h₁,h₂]

open Spec

theorem envelope (hb : 0 < b) (hs : Short b) :
    ∃ A r : ℝ, 0 ≤ A ∧ 0 < r ∧ Major (b/2) r A := by
  obtain ⟨r,hr,hr'⟩ := exists_between hs.1
  obtain ⟨C,hC,_,h⟩ := hs.2.2 r hr hr'
  refine ⟨scale b r C,r,scale_nn ..,hr,?_⟩
  intro n x hx y
  exact (gamma_bound (by positivity) x y hx
    (far_exp (fun n => (h n).1) hC hr _ _)).trans (decay_product x y hr)

theorem quadratic_loss (hb : 0 < b) (hs : Short b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n q, allowed n q → |F b n q - F b n 0| ≤ C*q^2 := by
  obtain ⟨A,r,ha,hr,h⟩ := envelope hb hs
  refine ⟨A * allowance r 0 * allowance r 2,
    mul_nonneg (mul_nonneg ha (allowance_nn ..)) (allowance_nn ..),?_⟩
  rw [F_eq]
  exact fun _ _ hq => quadratic (by positivity) h hr ha hq

end Kubo
end Half
