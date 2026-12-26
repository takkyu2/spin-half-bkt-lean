module

public import Half.BoxError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! The exponential cost of the quadratic and exceptional-site errors. -/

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


variable (Q : Mass.Witness (prob hr m l U)) {Y : Panel a U m l → Sites m l → ℝ}

theorem Allow.large_cost (hc : cold r a) (ht : Allow r t₀) (hl : (l:ℝ) ≤ 10^27*r)
    (b : Bool) :
    Q.E (fun z => ∑ i, fee (t₀ i) * delta false b z i ^ 2) ≤ 1 + m/10^6 + Q.loss := by
  have hp := hc.pos
  have hu := (linear_edge (U:=U) hr hc m l b false).square (fun i => fee (t₀ i))
    (fun _ => by unfold fee; positivity) (by
      intro i
      have he := ht.small (le_trans (by norm_num) (cold_huge hc)) i
      field_simp
      linarith)
  apply le_trans (Q.bill hu)
  rw [← Finset.sum_mul,← Finset.mul_sum]
  have he := ht.sum hl
  have hh : 4 * (∑ i, fee (t₀ i)) * (10^21/r) ≤ m/10^6 := by
    field_simp
    nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  linarith

theorem Allow.site_cost (hc : cold r a) (ht : Allow r t₀) (hl : (l:ℝ) ≤ 10^27*r) :
    Q.E (fun z => ∑ i, fee (t₀ i) * Mass.bit (dimSite z i)) ≤ m/10^6 + Q.loss := by
  have hu := Mass.rare (prob hr m l U) (fun i z => dimSite z i) univ
    (fun i => fee (t₀ i)) (d:=r/10^25) (C:=0) (by
      intro s _
      rw [zero_sub,← neg_mul]
      apply le_trans _ (shadows (U:=U) hr hc s)
      apply le_of_eq
      unfold Mass.chance
      congr 1
      funext z
      unfold Mass.bit
      split <;> simp [*])
  have he := Q.bill hu
  rw [zero_add] at he
  exact he.trans (add_le_add (ht.penalty (cold_huge hc) hl) le_rfl)

def object (φ : Bool → Map) (t : Sites m l → ℝ) (z : Panel a U m l) :=
  ∑ b, pair (φ b) (source t b z) (face z)

def noise (t : Sites m l → ℝ) (z : Panel a U m l) :=
  (∑ b, ∑ i, fee (t i) * delta false b z i ^2) +
    ∑ i, fee (t i) * Mass.bit (dimSite z i)

theorem Allow.noise (hc : cold r a) (ht : Allow r t₀) (hl : (l:ℝ) ≤ 10^27*r) :
    Q.E (Box.noise t₀) ≤ 2+3*(m/10^6 + Q.loss) := by
  change Q.E (fun z => Box.noise t₀ z) ≤ _
  simp only [Box.noise,Fintype.sum_bool,Q.add]
  linarith only [ht.site_cost hr Q hc hl,ht.large_cost hr Q hc hl true,
    ht.large_cost hr Q hc hl false]

end Box

end Sheet
end Half
