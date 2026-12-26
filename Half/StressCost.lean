module

public import Half.InitialCharge
public import Half.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! An exponential budget for each family of injectively located starting edges. -/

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


variable {ι : Type} [Fintype ι] {f : ι → Sites m l} (hr : Ready ρ a)
  (Q : Mass.Witness (prob hr m l (Label K)))


theorem square_cost (hc : cold ρ a) (s : Finset (Sites m l)) (b c : Bool) :
    Q.E (fun z => ∑ i ∈ s, ρ/10^30 * delta b c z i ^2) ≤ 1+s.card+Q.loss := by
  have hp := hc.pos
  let f (i : Sites m l) := if i ∈ s then ρ/10^30 else 0
  have he : 4*(ρ/10^30)*(10^21/ρ) ≤ 1/2 := by field_simp; linarith
  have ht := (Box.linear_edge (U:=Label K) hr hc m l c b).square f
    (fun i => by unfold f; split <;> positivity)
    (fun i => by unfold f; split <;> [exact he; norm_num])
  have hu := Q.bill ht
  simp only [f,mul_ite,ite_mul,mul_zero,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul] at hu
  refine hu.trans ?_
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) s.card),
    Nat.cast_nonneg (α:=ℝ) s.card]

theorem shadow_cost (hc : cold ρ a) (s : Finset (Sites m l)) :
    Q.E (fun z => ∑ i ∈ s, ρ/10^30 * Mass.bit (dimSite z i)) ≤ 1+s.card+Q.loss := by
  have hp := hc.pos
  have he := Mass.rare (prob hr m l (Label K)) (fun i z => dimSite z i) s
    (fun _ => ρ/10^30) (d:=ρ/10^25) (C:=0) (by
      intro t _
      rw [zero_sub,← neg_mul]
      refine le_trans ?_ (shadows (U:=Label K) hr hc t)
      apply le_of_eq
      unfold Mass.chance
      congr 1
      funext z
      unfold Mass.bit
      split <;> simp [*])
  apply le_trans (Q.bill he)
  rw [zero_add,sum_const,nsmul_eq_mul]
  have ht : Real.exp (ρ/10^30-ρ/10^25) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) s.card) ht]

theorem stress_cost (hc : cold ρ a) (hi : Function.Injective f) (b : Bool) :
    Q.E (fun z => ∑ i, ρ/10^30 * stress b z (f i)) ≤ 3*(1+Fintype.card ι+Q.loss) := by
  let s := univ.image f
  have ht (z : Photo a K m l) : ∑ i, ρ/10^30 * stress b z (f i) =
      ∑ i ∈ s, ρ/10^30 * stress b z i := (sum_image (f:=fun i => ρ/10^30 * stress b z i) hi.injOn).symm
  have hs : s.card = Fintype.card ι := by rw [show s = _ from rfl,card_image_of_injective _ hi,card_univ]
  have he (z : Photo a K m l) (i) :
      stress b z i = delta b true z i ^2+delta b false z i ^2+Mass.bit (dimSite z i) := by
    simp only [stress,gap,Fintype.sum_bool,delta]
  simp_rw [ht]
  simp only [he,mul_add,sum_add_distrib,Q.add]
  rw [← hs]
  linarith only [square_cost hr Q hc s b true,square_cost hr Q hc s b false,shadow_cost hr Q hc s]


end Vortex

end Sheet
end Half
