module

public import Half.ModeBasis
public import Half.Filters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Parseval, translations and the energy tested against the nearest-neighbour kernel. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half



namespace Modes

open scoped ComplexConjugate

variable {n K : ℕ} {x : ℝ}

variable [NeZero n]


def coef (k : G n) (t : Bool) (v : G n → ℝ) := ∑ y, φ k t y * v y
def spec (k : G n) (v : G n → ℝ) := ∑ t, coef k t v ^ 2

theorem spec_nn (k : G n) (v : G n → ℝ) : 0 ≤ spec k v := by unfold spec; positivity

theorem inversion (v : G n → ℝ) (y : G n) :
    ∑ k : G n, ∑ t, φ k t y * coef k t v = (n:ℝ)^2 * v y := by
  simp only [coef,Finset.mul_sum,← mul_assoc]
  conv_lhs =>
    arg 2; ext k
    rw [sum_comm]
  rw [sum_comm]
  simp only [← Finset.sum_mul,phi_orth,ite_mul,zero_mul,Fintype.sum_ite_eq]

theorem parseval (v w : G n → ℝ) :
    ∑ k : G n, ∑ t, coef k t v * coef k t w = (n:ℝ)^2 * ∑ y, v y * w y := by
  conv_lhs =>
    arg 2; ext k; arg 2; ext t; rw [coef,Finset.sum_mul]
  simp only [mul_right_comm (φ ..) (v _)]
  conv_lhs =>
    arg 2; ext k
    rw [sum_comm]
  rw [sum_comm,Finset.mul_sum]
  simp only [← Finset.sum_mul,inversion]
  exact sum_congr rfl fun _ _ => by ring

theorem total (v : G n → ℝ) : ∑ k, spec k v = (n:ℝ)^2 * ∑ y, v y^2 := by
  simp only [spec,sq]
  simpa only [sq] using parseval v v

theorem shift_right {I : Type} [Fintype I] [AddCommGroup I] (v w : I → ℝ) (s : I) :
    ∑ y, w y * v (y+s) = ∑ y, w (y-s) * v y := by
  let f (y : I) := w (y-s) * v y
  change _ = ∑ y, f y
  rw [← Equiv.sum_comp (Equiv.addRight s) f]
  refine sum_congr rfl fun y _ => ?_
  change _ = w (y+s-s) * v (y+s)
  rw [add_sub_cancel_right]

theorem translate (k : G n) (v : G n → ℝ) (b t : Bool) :
    coef k t (fun y => v (y+step b)) = ∑ y, φ k t (y-step b) * v y :=
  shift_right v (φ k t) (step b)

theorem translate_pair (k : G n) (v : G n → ℝ) (b : Bool) :
    coef k false (fun y => v (y+step b)) =
      (χ k (step b)).re * coef k false v + (χ k (step b)).im * coef k true v ∧
    coef k true (fun y => v (y+step b)) =
      (χ k (step b)).re * coef k true v - (χ k (step b)).im * coef k false v := by
  rw [translate,translate]
  simp only [coef,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
  constructor <;> refine sum_congr rfl fun y _ => ?_ <;> simp [φ,χ_sub] <;> ring

theorem adjacent (v : G n → ℝ) (b : Bool) :
    ∑ k, axis k b * spec k v = (n:ℝ)^2 * ∑ y, v y * v (y+step b) := by
  rw [← parseval v (fun y => v (y+step b))]
  refine sum_congr rfl fun k _ => ?_
  rw [spec,Fintype.sum_bool,Fintype.sum_bool,(translate_pair k v b).1,(translate_pair k v b).2,axis]
  ring

theorem weighted (v : G n → ℝ) :
    ∑ k, W (γ k) * spec k v =
      (n:ℝ)^2 * ((∑ y, v y ^2)/2 + (∑ b, ∑ y, v y * v (y+step b))/4) := by
  calc
    _ = ∑ k, (spec k v/2 + (axis k true * spec k v + axis k false * spec k v)/4) := by
      refine sum_congr rfl fun k _ => ?_
      rw [W,γ]; ring
    _ = _ := by
      rw [sum_add_distrib,← Finset.sum_div,← Finset.sum_div,sum_add_distrib,total,adjacent,
        adjacent,Fintype.sum_bool]
      ring

end Modes
end Half
