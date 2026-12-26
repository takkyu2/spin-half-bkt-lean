module

public import Half.Pixel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! A nonlinear phase increment has small pressure on weak coefficient profiles. -/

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


variable {φ : Bool → Map} {Y : Panel a U m l → Sites m l → ℝ}

def tangent (φ : Bool → Map) (z : Panel a U m l) (i : Sites m l) :=
  ∑ b, delta false b z i * φ b (fieldAt z i)

def Modelled (Y : Panel a U m l → Sites m l → ℝ) (φ : Bool → Map) :=
  ∀ z i, |Y z i - tangent φ z i| ≤
    10^8 * ((∑ b, delta false b z i ^2) + Mass.bit (dimSite z i))

omit [Fintype U] [Nonempty U] in
theorem limited (h : Modelled Y φ) (t : Sites m l → ℝ) (z : Panel a U m l) :
    ∑ i, t i * Y z i ≤ object φ t z + 1/1000 * noise t z := by
  simp only [object,pair,noise]
  rw [sum_comm,sum_comm (s:=univ (α:=Bool)) (t:=univ (α:=Sites m l))]
  simp only [source,← sum_add_distrib,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have ht : t i * (Y z i-tangent φ z i) ≤ |t i| *
      (10^8 * ((∑ b, delta false b z i ^2) + Mass.bit (dimSite z i))) :=
    (le_abs_self _).trans ((abs_mul ..).le.trans (mul_le_mul_of_nonneg_left (h z i)
      (abs_nonneg _)))
  simp only [tangent,delta,face,diff,fee,Fintype.sum_bool] at ht ⊢
  linarith only [ht]

theorem price (hc : cold r a) (hl : (l:ℝ) ≤ 10^27*r) (hd : Dyad l)
    (hm : l ∣ m) (hw : 100 ≤ (m:ℝ)) (ht : Allow r t₀)
    (hs : ∀ b, Smooth (φ b)) (hy : Modelled Y φ) :
    (prob hr m l U).Cost (fun z => ∑ i, t₀ i * Y z i) (m/2) := by
  apply Mass.check
  intro Q
  have hu (b) := (raw_rate (U:=U) hr hc ht b).final Q (hs b) hc.pos hl hd hm hw
  have hh := ht.noise hr Q hc hl
  refine le_trans (Q.mono (limited hy t₀)) ?_
  rw [Q.add,Q.mul]
  have he : Q.E (object φ t₀) ≤ 2*((m+Q.loss)/100) := by
    change Q.E (fun z => object φ t₀ z) ≤ _
    simp only [object,Fintype.sum_bool,Q.add]
    linarith only [hu true,hu false]
  linarith only [he,hh,Q.nn,hw]

end Box

end Sheet
end Half
