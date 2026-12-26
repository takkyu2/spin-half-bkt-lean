module

public import Half.BoxClose
public import Half.RareMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Nonlinear error budgets for a whole column of small energy. -/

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

namespace Box

local notation "Sites" => Modes.R

variable [NeZero n] [NeZero p] {Ω : Type} [Fintype Ω] {P : Mass Ω}
  (h : m = q*n) (k' : l = q*p) {C V : ℝ}

variable {t₀ : Sites m l → ℝ}


def fee (t : ℝ) := 10^11 * |t|

omit [NeZero m] in
theorem Allow.point (h : Allow r t₀) (i : Sites m l) : t₀ i ^ 2 ≤ r/(10^86*10^21) := by
  apply le_trans _ (h i.1)
  exact single_le_sum (f:=fun j => t₀ (i.1,j)^2) (fun _ _ => sq_nonneg _) (mem_univ i.2)

omit [NeZero m] in
theorem Allow.small (h : Allow r t₀) (hp : 1 ≤ r) (i : Sites m l) :
    fee (t₀ i) ≤ r/10^30 := by
  have ht := h.point i
  have := zero_le_one.trans hp
  apply le_of_sq_le_sq _ (by positivity)
  rw [fee,mul_pow,sq_abs]
  nlinarith

theorem Allow.sum (h : Allow r t₀) (hl : (l:ℝ) ≤ 10^27*r) :
    ∑ i, fee (t₀ i) ≤ m * (r/10^28) := by
  rw [Fintype.sum_prod_type]
  have he (x : ZMod m) : ∑ y, fee (t₀ (x,y)) ≤ r/10^28 := by
    have hi (v : ℝ) : fee v ≤ 10^78*v^2 + 1/10^56 := by
      have hh := sq_nonneg (10^67*|v|-1)
      unfold fee
      nlinarith [sq_abs v,abs_nonneg v]
    apply le_trans (sum_le_sum fun y _ => hi (t₀ (x,y)))
    rw [sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    linarith [h x,Nat.cast_nonneg (α:=ℝ) l]
  refine le_trans (sum_le_sum fun i _ => he i) ?_
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]

set_option exponentiation.threshold 5000 in
omit [NeZero a] in
theorem cold_huge (hc : cold r a) : 10^200 ≤ r := le_trans (by norm_num) hc.1

theorem Allow.penalty (h : Allow r t₀) (hp : 10^200 ≤ r) (hl : (l:ℝ) ≤ 10^27*r) :
    ∑ i, Real.exp (fee (t₀ i)- r/10^25) ≤ m/10^6 := by
  have hr : 0 < r := by linarith
  have he (i) : Real.exp (fee (t₀ i)-r/10^25) ≤ (10^27*r*10^6)⁻¹ := by
    rw [← neg_sub,Real.exp_neg]
    apply (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
    have hh := h.small (by linarith) i
    have ht := Real.add_one_le_exp (r/10^26)
    have he : 10^27*r*10^6 ≤ Real.exp (r/10^26)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hp hr.le]
    rw [sq,← Real.exp_add] at he
    exact he.trans (Real.exp_le_exp.mpr (by linarith))
  refine le_trans (sum_le_sum fun i _ => he i) ?_
  rw [sum_const,card_univ,count,nsmul_eq_mul,Nat.cast_mul]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) m)]

end Box

end Sheet
end Half
