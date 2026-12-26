module

public import Half.Bridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Extracting a pointwise bound from the separated-band estimate. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

open scoped Matrix
open Cylinder

namespace Cut

variable {l m b g d h i j : ℕ}


variable {a u v : ℕ}

theorem between (hc : 0 ≤ c) (hn : side n = 2*i+2*j) (k : ℕ)
    (hi : 3*h ≤ i) (hj : 3*h ≤ j) (hu : u < h) (hv : v < h) (y : Coord p) :
    norm c p k i j / freeZ 0 c n p ≤ avg c n p k (fun w =>
      curr w (↑(0+2*u:ℕ)) y * curr w (↑(2*h+2*h+2*v:ℕ)) y) := by
  let l := 2*h+v-u
  have hl : 0 < l ∧ l ≤ 3*h := by unfold l; omega
  have he := norm_decreases c p k (hl.2.trans hi) (hl.2.trans hj)
  have ht : side n = 2*l+2*(i+j-l) := by omega
  rw [norm_cross c p k l,trace_id hc ht (by omega) (by omega)] at he
  rw [at_origin,sub_self,← Nat.cast_sub (by omega),
    show 2*h+2*h+2*v-(0+2*u) = 2*l by unfold l; omega,div_le_iff₀ (freeZ_pos ..)]
  exact he

theorem per_cut (hc : 0 ≤ c) (hn : side n = 2*i+2*j) (k : ℕ)
    (hi : 3*h ≤ i) (hj : 3*h ≤ j) (y : Coord p) :
    (h:ℝ)^2 * (norm c p k i j / freeZ 0 c n p) ≤
      avg c n p k (fun w => pair h w y) := by
  have ht := sum_le_sum (s:=range h) fun u hu =>
    sum_le_sum (s:=range h) fun v hv =>
      between hc hn k hi hj (mem_range.mp hu) (mem_range.mp hv) y
  simp only [sum_const,card_range,nsmul_eq_mul] at ht
  rw [sq,mul_assoc]
  simp only [pair,sample,Finset.sum_mul,Finset.mul_sum,avg_sum]
  rw [sum_comm]
  exact ht

theorem extract (hc : 0 ≤ c) (hn : side n = 2*i+2*j) (ha : 0 < a)
    (hi : 3*a^2 ≤ i) (hj : 3*a^2 ≤ j) (hp : a^2 ≤ side p) :
    ∀ᶠ k in atTop, norm c p k i j ≤ budget c / (a:ℝ)^3 * freeZ 0 c n p := by
  filter_upwards [separated_bands hc ha (by omega : 8*a^2 ≤ side n) hp] with k hk
  rw [avg_sum] at hk
  have ht := (sum_le_sum (s:=univ) fun (y : Coord p) _ => per_cut hc hn k hi hj y).trans hk
  simp only [sum_const,card_univ,Coord,ZMod.card,nsmul_eq_mul,Nat.cast_pow] at ht
  have hpos := side_pos p
  have hz := freeZ_pos 0 c n p
  field_simp at ht ⊢
  linarith only [ht]

theorem env (hc : 0 ≤ c) (ha : 0 < a)
    (hi : 3*a^2 ≤ i) (hj : 3*a^2 ≤ j) (hp : a^2 ≤ side p)
    (hp' : side p ≤ 2*(2*i+2*j)) :
    ∀ᶠ k in atTop, norm c p k i j ≤
      budget c / (a:ℝ)^3 * Real.exp (c * (Real.pi/2)^2 * 2) * bulk c p ^ (2*i+2*j) := by
  let n := 2*i+2*j-4
  have h : 0 < a^2 := by positivity
  have hn : side n = 2*i+2*j := by unfold n side; omega
  have hw : (side p : ℝ) ≤ 2*side n := by exact_mod_cast (show side p ≤ 2*side n by omega)
  filter_upwards [extract hc hn ha hi hj hp] with k hk
  rw [← hn,mul_assoc]
  exact hk.trans (mul_le_mul_of_nonneg_left (charge_le hc hw)
    (div_nonneg (budget_pos hc).le (by positivity)))

end Cut


end Clock
end Half
