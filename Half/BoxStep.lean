module

public import Half.ScaleBill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! One conditional estimate for a change of dyadic scale. -/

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


theorem split_pair (h : m = (q*2)*n) (g : l = (q*2)*p)
    (u : m = q*(2*n)) (v : l = q*(2*p)) (T : Sites m l → ℝ) (F : Field m l) :
    level h g φ T F = level (q:=2) rfl rfl φ (total u v T) (fun b => mean u v (F b)) := by
  simp only [level,pair,coarse_total h g u v,coarse_mean h g u v]

theorem Rate.jump (h : m = (q*2)*n) (g : l = (q*2)*p)
    (u : m = q*(2*n)) (s : l = q*(2*p)) (H : Rate P T F v r) (hs : Smooth φ)
    (hp : 0 < r) (hl : (l:ℝ) ≤ 10^27*r)
    (hy : 0 < y) (hq : 1 ≤ 10^10*y^2*q) (ht : 1 ≤ 10^10*y^2*↑(2*p:ℕ)) :
    Q.E (fun z => level u s φ (T z) (F z)) ≤ Q.E (fun z => level h g φ (T z) (F z)) +
      y * (5*(1+m/10^6+Q.loss)) := by
  let G := fun z b => mean u s (F z b)
  let X := fun z => total u s (T z)
  have he (z) : level u s φ (T z) (F z) ≤ level h g φ (T z) (F z) +
      y * (xrate q * power (X z) + vrate q y * slopes (G z)) := by
    rw [split_pair h g u s]
    exact paired rfl rfl hs (by unfold xrate; positivity)
      (by have := NeZero.pos q; unfold vrate; positivity) hy (matched q hy) _ _
  have hx : Q.E (fun z => xrate q * power (X z)) ≤ 1+m/10^6+Q.loss := H.tx u s Q
  have hy' (b d) : Q.E (fun z => vrate q y * power (diff d (G z b))) ≤ 1+m/10^6+Q.loss :=
    H.ty u s Q hp hl hy hq ht b d
  apply le_trans (Q.mono he)
  rw [Q.add,Q.mul]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hy.le
  simp only [slopes,Fintype.sum_bool,mul_add,Q.add]
  linarith only [hx,hy' false false,hy' false true,hy' true false,hy' true true]

theorem singleton (h : m = 1*n) (g : l = 1*p) (T : Sites m l → ℝ) (F : Field m l) :
    level h g φ T F = pair φ T F := by
  rw [level,pair,pair,tiling_sum h g (fun i => T i * _)]
  have he : (univ : Finset (G 1)) = {0} := by
    ext x
    rw [mem_singleton]
    exact iff_of_true (mem_univ _) (Subsingleton.elim x 0)
  simp only [mean,total,he,sum_singleton,Nat.cast_one,inv_one,one_pow,one_mul]

end Box

end Sheet
end Half
