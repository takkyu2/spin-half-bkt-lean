module

public import Half.Periodic
public import Half.RealSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Column covariance in the real skew sector. The insertion and its eigenbasis are independent of width. -/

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

namespace Wave

variable {N l m i j u : ℕ} {q r : ℝ}


def raw (p k : ℕ) (c : ℝ) (i j : ℕ) :=
  let T := bare p k c
  let A := front p k c 1
  (A*T^i*Aᵀ*T^j).trace

theorem raw_expand (p k : ℕ) (c : ℝ) :
    ∃ (w a b : Ribbon p k × Ribbon p k → ℝ), (∀ z, 0 ≤ w z) ∧ ∀ i j,
      raw p k c i j = ∑ z, w z * (a z ^ i * b z ^ j) :=
  expansion (bare_symm ..) _

theorem raw_symm (p k : ℕ) (c : ℝ) (i j : ℕ) : raw p k c i j = raw p k c j i := by
  simp only [raw,front_skew,mul_neg,neg_mul,trace_neg]
  rw [Matrix.mul_assoc _ (front p k c 1),trace_mul_comm,← Matrix.mul_assoc]

theorem raw_even (p k : ℕ) (c : ℝ) (i j : ℕ) : raw p k c (2*i) (2*j) = H p k c 1 i j := by
  rw [H,energy_eq (bare_symm ..)]; rfl

theorem raw_down (c : ℝ) (p k : ℕ) (hi : l ≤ i) (hj : l ≤ j) :
    H p k c 1 i j ≤ H p k c 1 l (i+j-l) := by
  refine Cut.inward ?_ ?_ hi hj
  · intro b d
    rw [← raw_even,← raw_even,raw_symm]
  intro b d
  exact Cut.convex (size_nn _) (size_nn _) (middle (bare_symm ..) _
    (show b+(b+2)=2*(b+1) by omega) (show d+(d+2)=2*(d+1) by omega))

theorem raw_rows (hc : 0 ≤ c) (hi : 1 ≤ i) (hj : i < side n) (p k : ℕ) :
    (side p:ℝ) * raw p k c (i-1) (side n-1-i) =
    -rows p k c (i : Coord n) * freeZ 0 c n p := by
  have hh (b : ℕ) (hb : b < side n) (a : Web n p k) : band b 1 a = rod (vRoll a b) := by
    simp only [band_range (by omega : b+1 ≤ side n),sum_range_one,Nat.add_zero,row]
  have h := cross_band (k:=k) (p:=p) hc (b:=0) (l:=1) (j:=i) (s:=1)
    (show 0+1 ≤ i by omega) (by omega : i+1 ≤ side n)
  simp only [hh 0 (by omega),hh i hj,Nat.cast_zero,zero_add,Nat.add_zero,
    show side n-(i+1) = side n-1-i by omega] at h
  simp only [rows,avg_def,raw,front_skew,mul_neg,neg_mul,trace_neg]
  rw [← h]
  have := freeZ_pos 0 c n p
  field_simp

theorem raw_limit (hc : 0 ≤ c) (hi : 1 ≤ i) (hj : i < side n) (p : ℕ) :
    Tendsto (fun k => (side p : ℝ) * raw p k c (i-1) (side n-1-i)) atTop
      (𝓝 (-marginal c p (i:Coord n) * freeZ 0 c n p)) := by
  simp_rw [raw_rows hc hi hj]
  exact (rows_limit hc p _).neg.mul_const _

theorem mirror (hc : 0 ≤ c) (hi : 1 ≤ i) (hj : i < side n) (p : ℕ) :
    marginal c p (↑(side n-i:ℕ):Coord n) = marginal c p (i:Coord n) := by
  have he (k) : rows p k c (↑(side n-i:ℕ):Coord n) = rows p k c (i:Coord n) := by
    have ht := raw_rows hc (by omega : 1 ≤ side n-i) (by omega : side n-i < side n) p k
    rw [show side n-i-1=side n-1-i by omega,show side n-1-(side n-i)=i-1 by omega,
      raw_symm,raw_rows hc hi hj] at ht
    exact neg_injective (mul_right_cancel₀ (freeZ_pos ..).ne' ht.symm)
  exact tendsto_nhds_unique (rows_limit hc p _) ((rows_limit hc p _).congr'
    (Eventually.of_forall fun k => (he k).symm))

end Wave

end Clock
end Half
