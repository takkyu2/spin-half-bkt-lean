module

public import Half.BoxStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! From all one-site pairings to the root of the aligned square hierarchy. -/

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

variable {T : Ω → Sites m l → ℝ} {F : Ω → Field m l} {v : Sites m l → ℝ}
  {y : ℝ} {φ : Map} (Q : Mass.Witness P)


theorem Rate.tree (H : Rate P T F v r) (hs : Smooth φ) (hp : 0 < r)
    (hl : (l:ℝ) ≤ 10^27*r) {N : ℕ} (ht : l = 2^N)
    (i : ℕ) (h : m = 2^i*n) (g : l = 2^i*p) :
    Q.E (fun z => pair φ (T z) (F z)) ≤ Q.E (fun z => level h g φ (T z) (F z)) +
      (∑ j ∈ range i, coin j (N-j)) * (5*(1+m/10^6+Q.loss)) := by
  induction i generalizing n p with
  | zero => simp only [pow_zero,singleton,range_zero,sum_empty,zero_mul,add_zero,le_refl]
  | succ i ih =>
    have h₁ : m = 2^i*(2*n) := by rw [h,pow_succ,mul_assoc]
    have h₂ : l = 2^i*(2*p) := by rw [g,pow_succ,mul_assoc]
    have he : 2*p = 2^(N-i) := by
      have hh : i ≤ N := (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp (by
        rw [← ht,h₂]
        exact Nat.le_mul_of_pos_right _ (NeZero.pos _))
      exact Nat.eq_of_mul_eq_mul_left (show 0 < (2:ℕ)^i by positivity) (by
        rw [← h₂,← pow_add,Nat.add_sub_of_le hh,ht])
    rw [sum_range_succ,add_mul]
    have hu : 1 ≤ 10^10*coin i (N-i)^2*↑(2^i:ℕ) := by push_cast; exact coin_large ..
    have hv : 1 ≤ 10^10*coin i (N-i)^2*↑(2*p:ℕ) := by rw [he]; push_cast; exact coin_small ..
    have hj := H.jump Q (q:=2^i) (n:=n) (p:=p) (by rw [h,pow_succ])
      (by rw [g,pow_succ]) h₁ h₂ hs hp hl (coin_pos ..) hu hv
    simpa only [add_assoc,add_left_comm,add_comm] using!
      (ih h₁ h₂).trans (add_le_add hj le_rfl)

theorem Rate.end_bill (H : Rate P T F v r) (hs : Smooth φ)
    (h : m = q*n) (g : l = q*1) :
    1000 * Q.E (fun z => level h g φ (T z) (F z)) ≤ 2*m+1+Q.loss := by
  have he (z) : 1000 * level h g φ (T z) (F z) ≤ ∑ i, 10^23 * |total h g (T z) i| := by
    rw [level,pair,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq (abs_mul ..))
      (by norm_num : (0:ℝ) ≤ 1000)).trans ?_
    have ht := hs.bound (fun b => mean h g (F z b) i)
    nlinarith [mul_le_mul_of_nonneg_left ht (abs_nonneg (total h g (T z) i))]
  rw [← Q.mul]
  have hu := Q.bill ((H.block h g).absolute (10^23))
  apply le_trans (Q.mono he)
  refine hu.trans ?_
  rw [count,Nat.mul_one,← Finset.sum_mul,total_sum]
  have hh : (n:ℝ) ≤ m := by exact_mod_cast (show n ≤ m by rw [h]; exact Nat.le_mul_of_pos_left _ (NeZero.pos q))
  linarith [H.sum,Nat.cast_nonneg (α:=ℝ) m]

end Box

end Sheet
end Half
