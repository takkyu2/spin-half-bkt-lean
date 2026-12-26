module

public import Half.Mixture
public import Half.SheetTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! The two input estimates for the measured untwisted torus. -/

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


def fieldAt (z : Panel a U m l) (v : Modes.R m l) := value (z v.1 v.2).1

def delta (b c : Bool) (z : Panel a U m l) (v : Modes.R m l) :=
  fieldAt z v c - fieldAt z (v+dir b) c

def norm2 (v : Bool → ℝ) := ∑ b, v b ^ 2

def dimSite (z : Panel a U m l) (v : Modes.R m l) :=
  norm2 (fieldAt z v) ≤ 1/100000

def cold (r : ℝ) (a : ℕ) := 2^3500 ≤ r ∧ Sized r a

omit [NeZero a] in
theorem cold.pos (hc : cold r a) : 0 < r := lt_of_lt_of_le (by positivity) hc.1

theorem distribution (hc : cold r a)
    (b c : Bool) (v : Modes.R m l → ℝ) :
    (prob hr m l U).sumExp (fun z => ∑ i, v i * delta b c z i) ≤
      2 * Real.exp (10^21/r * power v) := by
  apply mixture
  intro M u
  have h := dim_side hr.ge m
  have e := dim_side hr.ge l
  obtain ⟨h₁,h₂⟩ := infra hr h e
  have ht := gradient (layout h e) (fair h e M) h₁ h₂ hc.pos hc.2 b c v
  have hg : links (shifts (side (dim a m)) (side (dim a l))) =
      gridNet (dim a m) (dim a l) := rect_links _ _
  rw [hg] at ht
  simp only [delta,fieldAt,component_read]
  exact ht

theorem shadows (hc : cold r a) (s : Finset (Modes.R m l)) :
    (prob hr m l U).avg (fun z => if ∀ v ∈ s, dimSite z v then 1 else 0) ≤
      Real.exp (-(r/10^25)*s.card) := by
  apply mixture
  intro M u
  have h := dim_side hr.ge m
  have e := dim_side hr.ge l
  obtain ⟨h₁,h₂⟩ := infra hr h e
  let J : ↥s → G a ↪ Rect (dim a m) (dim a l) := fun v => cell h e v.val
  have hj : Exclusive J := fun v w x y he => Subtype.ext
    (Prod.mk.inj ((tiled h e).injective he)).1
  let T := univ.filter fun i => ∀ v ∈ s, dimSite (readout h e M u i) v
  have ht := small_blocks h₁ h₂ hc.1 hc.2 hj (fun v => chart h e v.val)
    (fun v => fair h e M v.val) T (by
      intro i hi v
      have hu := (Finset.mem_filter.mp hi).2 v.val v.prop
      simp only [dimSite,norm2,fieldAt,component_read] at hu
      exact hu)
  have hg : links (shifts (side (dim a m)) (side (dim a l))) =
      gridNet (dim a m) (dim a l) := rect_links _ _
  rw [hg,Fintype.card_coe] at ht
  simp only [mul_ite,mul_one,mul_zero,← Finset.sum_filter]
  exact ht

end Sheet
end Half
