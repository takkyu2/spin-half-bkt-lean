module

public import Half.Decay
public import Half.Trim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Thermodynamic convergence of the longitudinal marginal, and its column representation. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}


open Cut

def marginal (c : ℝ) (p : ℕ) (x : Coord n) := ∑ y : Coord p, gamma c n p x y

theorem marginal_limit (hc : 0 ≤ c) (x : ℕ) :
    ∃ r, Tendsto (fun n => marginal (n := n) c n x) atTop (𝓝 r) := by
  let f (n i : ℕ) := gamma c n n x i
  refine approx_limit fun ε he => ?_
  obtain ⟨l,hl,hε⟩ := ((eventually_ge_atTop 6).and ((tendsto_sum_nat_add
    (decay c)).eventually_lt_const (half_pos he))).exists
  refine ⟨fun n => ends (f n) l,ends_converge (fun i => gamma_limit hc x i) l,?_⟩
  filter_upwards [eventually_ge_atTop (2*l)] with n hn
  have hs : 2*l ≤ side n := by unfold side; omega
  have hh := trim_sum (f := f n) (by omega : 1 ≤ l) hs (fun i hi hj => mirror hc hi hj _)
  have ht := middle_tail (f := f n) hs (decay_sum c) (decay_nn hc)
    fun i hi hj => either_side hc (by omega : 6 ≤ i) (by omega) _
  rw [Real.dist_eq,marginal,coord_sum]
  change |∑ i ∈ range (side n), f n i - ends (f n) l| ≤ ε
  rw [hh,add_sub_cancel_left]
  linarith only [ht,hε]

def v (a : Web n p k) (x : Coord n) (y : Coord p) := (flux (vRoll a x y) : ℝ)

theorem v_shift (x z : Coord n) (y u : Coord p) (k : ℕ) (c : ℝ) :
    avg c n p k (fun a => v a x y * v a z u) =
      avg c n p k (fun a => v a 0 0 * v a (z-x) (u-y)) := by
  have he (x z : Coord n) (y u : Coord p) :
      avg c n p k (fun a => v a x y * v a z u) =
      avg c p n k (fun a => curr a y x * curr a u z) :=
    swap_avg (fun a : Web p n k => curr a y x * curr a u z)
  rw [he,he,at_origin]
  rfl

def rows (p k : ℕ) (c : ℝ) (x : Coord n) :=
  (side p:ℝ) * avg c n p k (fun a => rod (vRoll a 0) * rod (vRoll a x))

theorem row_value (p k : ℕ) (c : ℝ) (x : Coord n) :
    rows p k c x = ∑ y : Coord p, avg c n p k (fun a => v a 0 0 * v a x y) := by
  have he (z : Coord p) :
      ∑ y, avg c n p k (fun a => v a 0 z * v a x y) =
      ∑ y, avg c n p k (fun a => v a 0 0 * v a x y) := by
    refine Fintype.sum_equiv (Equiv.subRight z) _ _ fun y => ?_
    rw [v_shift,sub_zero]; rfl
  let K := ∑ y, avg c n p k (fun a => v a 0 0 * v a x y)
  have ht : avg c n p k (fun a => (∑ z, v a 0 z) * ∑ y, v a x y) = side p * K := by
    simp only [Finset.sum_mul,avg_sum]
    simp only [Finset.mul_sum,avg_sum,he, K,sum_const,card_univ,Coord,ZMod.card,nsmul_eq_mul]
  rw [rows]
  have hh (a : Web n p k) : rod (vRoll a 0) * rod (vRoll a x) =
      ((side p:ℝ)^2)⁻¹ * ((∑ z, v a 0 z) * ∑ y, v a x y) := by
    unfold rod v; ring
  simp_rw [hh,avg_mul,ht]
  have := side_pos p
  change _ = K
  field_simp

theorem rows_limit (hc : 0 ≤ c) (p : ℕ) (x : Coord n) :
    Tendsto (fun k => rows p k c x) atTop (𝓝 (marginal c p x)) := by
  simp_rw [row_value]
  exact tendsto_finsetSum _ (fun y _ => gamma_clock hc x y)


end Clock
end Half
