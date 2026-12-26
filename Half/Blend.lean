module

public import Half.CrossRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Convexity and vertical translation invariance of the transfer price. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet

open Matrix NormedSpace Polar
open scoped Matrix

variable {n p k a m l : ℕ} {r : ℝ}

open Clock (Ribbon TM Web price bill hRoll vRoll)

open Modes hiding R

variable [NeZero a] [NeZero m] [NeZero l]

set_option synthInstance.maxSize 512

variable {U : Type} [Fintype U] [Nonempty U] {w q j : ℕ} [NeZero w] [NeZero q] [NeZero j]

open Form Cylinder

variable (hr : Ready r a) (g : a*l ≤ side p) {c d t : ℝ}


variable {I : Type} [Fintype I]

theorem blend (α : I → ℝ) (ha : ∀ i, 0 ≤ α i) (ht : ∑ i, α i ≤ 1)
    (f : I → Panel a U w l → ℝ) (C : I → ℝ)
    (h : ∀ i, (kit hr g w U).costs (f i) (C i))
    (F : Panel a U w l → ℝ) (hf : ∀ z, F z ≤ ∑ i, α i * f i z)
    (hc : ∑ i, α i * C i ≤ c) : (kit hr g w U).costs F c := by
  let σ := Equiv.refl U
  have he := fun i => (charge_iff hr g σ _ _).mp (h i)
  unfold Charge at he
  choose D hD using he
  rw [charge_iff hr g σ]
  refine ⟨∑ i, α i * D i,?_⟩
  filter_upwards [eventually_all.mpr hD] with e he
  refine Mass.holder _ α ha ht _ _ he ?_ ?_
  · intro z
    simp only [roll_eq,Finset.mul_sum]
    rw [sum_comm (f := fun i j => α i * _)]
    exact sum_le_sum fun _ _ => hf _
  simp only [mul_add,sum_add_distrib]
  apply add_le_add le_rfl
  simp_rw [mul_left_comm (α _) (↑(2*2^e : ℕ):ℝ),← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

abbrev expense (hr : Ready r a) (f : Panel a U w l → ℝ) (c : ℝ) :=
  (kit hr (dim_side hr.ge l).ge w U).costs f c

theorem shift_cost (i : ZMod l) (f : Panel a U w l → ℝ)
    (hf : expense hr f c) : expense hr (f ∘ slideY i) c := by
  let σ := Equiv.refl U
  unfold expense at *
  rw [charge_iff hr _ σ] at hf ⊢
  obtain ⟨D,hD⟩ := hf
  refine ⟨D,?_⟩
  filter_upwards [hD] with j hj
  rw [roll_slide]
  exact cost_slide hr i _ hj

theorem average_price (f : ZMod l → Panel a U w l → ℝ)
    (h : ∀ i, expense hr (f i) c) (F : Panel a U w l → ℝ)
    (hf : ∀ z, ∑ i, f i z = l * F z) : expense hr F c := by
  have hl : 0 < (l:ℝ) := Nat.cast_pos.mpr (NeZero.pos l)
  refine blend hr _ (fun _ : ZMod l => (l:ℝ)⁻¹) (fun _ => by positivity) ?_ f (fun _ => c)
    h F ?_ ?_
  · simp [ZMod.card,hl.ne']
  · intro z
    rw [← Finset.mul_sum,hf,inv_mul_cancel_left₀ hl.ne']
  rw [← Finset.mul_sum,sum_const,card_univ,ZMod.card,nsmul_eq_mul,inv_mul_cancel_left₀ hl.ne']

end Sheet
end Half
