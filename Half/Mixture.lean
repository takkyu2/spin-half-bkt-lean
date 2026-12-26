module

public import Half.Decode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Conditioning on the balanced axes and the auxiliary marks. -/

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

open Modes (R)

variable (h : side n = a*m) (e : side p = a*l)


theorem flags_count (ha : Even a) (m l : ℕ) [NeZero m] [NeZero l] :
    Fintype.card (Flags a m l) * batch a l ^ m = 1 := by
  have := exists_map ha
  unfold Flags Grid
  rw [batch,Fintype.card_fun,ZMod.card,Nat.cast_pow,inv_pow,mul_inv_cancel₀ (by positivity)]

theorem avg_mixture (f : Panel a U m l → ℝ) :
    (prob hr m l U).avg f = ∑ M : Flags a m l, batch a l ^ m *
      ∑ u : Grid U m l, lot U ^ (m*l) * ∑ i, Polar.law (gridNet (dim a m) (dim a l)) r
        (colour (dim_side hr.ge m) (dim_side hr.ge l) M) i *
        f (readout (dim_side hr.ge m) (dim_side hr.ge l) M u i) := by
  rw [Mass.avg,← Equiv.sum_comp (decode (dim_side hr.ge m) (dim_side hr.ge l) U),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun M _ => ?_
  rw [Finset.mul_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [decode,Equiv.coe_fn_mk,prob,law,payment,weight,wall_read _ (dim_side hr.ge l),
    physical_law]
  have hp := freeZ_pos 0 (2*r) (dim a m) (dim a l)
  field_simp

theorem mixture (f : Panel a U m l → ℝ)
    (hc : ∀ (M : Flags a m l) (u : Grid U m l),
      ∑ i, Polar.law (gridNet (dim a m) (dim a l)) r
        (colour (dim_side hr.ge m) (dim_side hr.ge l) M) i *
        f (readout (dim_side hr.ge m) (dim_side hr.ge l) M u i) ≤ c) :
    (prob hr m l U).avg f ≤ c := by
  rw [avg_mixture]
  calc
    _ ≤ ∑ _ : Flags a m l, batch a l ^ m * ∑ _ : Grid U m l, lot U ^ (m*l) * c := by
      refine sum_le_sum fun M _ => mul_le_mul_of_nonneg_left ?_ (by unfold batch; positivity)
      exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hc M u) (pow_pos (lot_pos U) _).le
    _ = c := by
      simp only [sum_const,card_univ,nsmul_eq_mul]
      rw [← mul_assoc _ (lot U ^ _),lot_count,one_mul,← mul_assoc,flags_count hr.even,one_mul]

include h e hr in
omit [NeZero a] [NeZero m] [NeZero l] in
theorem infra : Four (links (shifts (side n) (side p))) ∧
    Dom (links (shifts (side n) (side p))) r := by
  have ht : links (shifts (side n) (side p)) = gridNet n p := rect_links n p
  rw [ht]
  exact ⟨four n p,gaussian (h.symm ▸ hr.even.mul_right m) (e.symm ▸ hr.even.mul_right l) hr.nn⟩

end Sheet
end Half
