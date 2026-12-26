module

public import Half.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! The two exponential budgets for a measured square at each level. -/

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


theorem Rate.tx (H : Rate P T F v r) :
    Q.E (fun z => xrate q * power (total h k' (T z))) ≤ 1 + m/10^6 + Q.loss := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hp : 0 < (q:ℝ) := by linarith
  apply block_cost (H.block h k') Q (by unfold xrate; positivity)
  · intro i
    refine (mul_le_mul_of_nonneg_left (H.sub h k' i) (by unfold xrate; positivity)).trans ?_
    unfold xrate
    field_simp
    norm_num
  rw [total_sum]
  refine (mul_le_mul_of_nonneg_left H.sum (by unfold xrate; positivity)).trans ?_
  unfold xrate
  field_simp
  nlinarith [Nat.cast_nonneg (α:=ℝ) m]

theorem vrate_bound (hy : 0 < y) {d : ℕ} (hd : 1 ≤ 10^10*y^2*d) (q : ℕ) :
    vrate q y ≤ (q:ℝ)*d/10^56 := by
  unfold vrate
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) q)]

include h k' in
omit [NeZero m] [NeZero l] [NeZero n] [NeZero p] [NeZero q] in
theorem vtotal (hp : 0 < r) (hl : (l:ℝ) ≤ 10^27*r)
    (hy : 0 < y) (hq : 1 ≤ 10^10*y^2*q) :
    4*vrate q y*(↑(n*p:ℕ)*(10^21/r)) ≤ m/10^6 := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (vrate_bound hy hq q) (by norm_num : (0:ℝ) ≤ 4)) (by positivity)).trans ?_
  have he : (m:ℝ) = q*(n:ℝ) := by exact_mod_cast h
  have hu : (l:ℝ) = q*(p:ℝ) := by exact_mod_cast k'
  rw [hu] at hl
  rw [he,Nat.cast_mul]
  field_simp
  linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (q:ℝ)*n),
    mul_nonneg (by positivity : 0 ≤ (q:ℝ)*n) hp.le]

theorem Rate.ty (H : Rate P T F v r) (hp : 0 < r) (hl : (l:ℝ) ≤ 10^27*r)
    (hy : 0 < y) (hq : 1 ≤ 10^10*y^2*q) (hs : 1 ≤ 10^10*y^2*p) (b d : Bool) :
    Q.E (fun z => vrate q y * power (diff d (mean h k' (F z b)))) ≤ 1 + m/10^6 + Q.loss := by
  apply block_cost (H.slope h k' b d) Q (by unfold vrate; positivity)
  · intro _
    have hm := vrate_bound hy hs q
    rw [← Nat.cast_mul,← k'] at hm
    field_simp
    linarith
  rw [sum_const,card_univ,count,nsmul_eq_mul]
  exact vtotal h k' hp hl hy hq

end Box

end Sheet
end Half
