module

public import Half.BoxTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Uniform pairing estimate in a dyadic box with no entropy loss per level. -/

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


theorem Rate.final (H : Rate P T F v r) (hs : Smooth φ) (hp : 0 < r)
    (hl : (l:ℝ) ≤ 10^27*r) (ht : Dyad l) (hm : l ∣ m) (hw : 100 ≤ (m:ℝ)) :
    Q.E (fun z => pair φ (T z) (F z)) ≤ (m+Q.loss)/100 := by
  obtain ⟨n,hn⟩ := hm
  have : NeZero n := ⟨fun he => NeZero.ne m (by rw [hn,he,mul_zero])⟩
  obtain ⟨N,hN⟩ := ht
  have he : m = 2^N*n := by rw [← hN,hn]
  have hg : l = 2^N*1 := by rw [mul_one,hN]
  have h₁ := H.tree Q hs hp hl hN N he hg
  have h₂ := H.end_bill Q hs he hg
  have h₃ := mul_le_mul_of_nonneg_right (coin_sum N)
    (by have := Q.nn; positivity : 0 ≤ 5*(1+(m:ℝ)/10^6+Q.loss))
  linarith only [h₁,h₂,h₃,Q.nn,hw]

def face (z : Panel a U m l) (b : Bool) (i : Sites m l) := fieldAt z i b

theorem linear_edge (hc : cold r a) (m l : ℕ) [NeZero m] [NeZero l] (b d : Bool) :
    (prob hr m l U).Linear (fun i z => diff d (face z b) i) 1 (fun _ => 10^21/r) := by
  have := hc.pos
  refine ⟨fun _ => by positivity,fun t => ?_⟩
  rw [Mass.Cost,Real.exp_add,← Finset.mul_sum]
  exact (distribution hr hc d b t).trans
    (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le)

def Allow (r : ℝ) (t : Sites m l → ℝ) := ∀ i, ∑ y, t (i,y)^2 ≤ r/(10^86*10^21)

def source (t : Sites m l → ℝ) (b : Bool) (z : Panel a U m l) (i : Sites m l) :=
  t i * diff false (face z b) i

theorem raw_rate (hc : cold r a) {t : Sites m l → ℝ} (ht : Allow r t) (b : Bool) :
    Rate (prob hr m l U) (source t b) face (fun i => 10^21/r*t i^2) r := by
  have hp := hc.pos
  refine ⟨?_,?_,linear_edge hr hc m l⟩
  · refine ⟨fun i => by positivity,fun f => ?_⟩
    have he := (linear_edge (U:=U) hr hc m l b false).price fun i => f i * t i
    simpa only [source,mul_pow,mul_assoc,mul_comm,mul_left_comm] using! he
  intro i
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (ht i) (by positivity : 0 ≤ 10^21/r)).trans ?_
  field_simp
  norm_num

end Box

end Sheet
end Half
