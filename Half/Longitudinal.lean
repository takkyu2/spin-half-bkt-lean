module

public import Half.Extract
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Summable longitudinal decay, including odd circumferences via asymmetric cut positions. -/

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


variable {a r : ℕ}

def capV (c : ℝ) := budget c * Real.exp (c * (Real.pi/2)^2 * 2)
theorem capV_pos (hc : 0 ≤ c) : 0 < capV c := mul_pos (budget_pos hc) (Real.exp_pos _)

theorem clock_bound (hc : 0 ≤ c) (ha : 0 < a)
    (hi : 6*a^2 ≤ i) (hj : 6*a^2 ≤ j) (hn : side n = i+j) (x : Coord n) :
    ∀ᶠ k in atTop, |moment c n k 0 x i| ≤ capV c / (a:ℝ)^3 := by
  let b := i/2
  let d := i-b
  let u := j/2
  let v := j-u
  have hh : 0 < a^2 := by positivity
  have hb : 3*a^2 ≤ b := by unfold b; omega
  have hd : 3*a^2 ≤ d := by unfold d b; omega
  have hu : 3*a^2 ≤ u := by unfold u; omega
  have hv : 3*a^2 ≤ v := by unfold v u; omega
  have he : b+d = i := by unfold d b; omega
  have he' : v+u = j := by unfold v u; omega
  have hp : a^2 ≤ side n := by omega
  filter_upwards [env hc ha hb hu hp (by unfold b u; omega),
    env hc ha hd hv hp (by unfold d b v u; omega)] with k hx hy
  have h := cs_cross hc 0 x k (show 0 < b by omega) (show 0 < u by omega)
    (show 0 < d by omega) (show 0 < v by omega)
  rw [he,he',trace_id hc hn (by omega) (by omega)] at h
  have hz := h.trans (mul_le_mul hx hy (size_nn _) ((size_nn _).trans hx))
  rw [mul_mul_mul_comm,← pow_add,show 2*b+2*u+(2*d+2*v)=side n*2 by omega,
    pow_mul,← sq,← mul_pow] at hz
  have h₁ := budget_pos hc
  have h₂ := bulk_pos hc n
  have h₃ := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    ((sq_abs _).le.trans hz)
  rw [abs_mul,abs_of_pos (freeZ_pos ..)] at h₃
  apply le_of_mul_le_mul_right _ (freeZ_pos 0 c n n)
  rw [capV,mul_div_right_comm]
  exact h₃.trans (mul_le_mul_of_nonneg_left (Cylinder.floor hc n n) (by positivity))

theorem quantum_bound (hc : 0 ≤ c) (ha : 0 < a)
    (hi : 6*a^2 ≤ i) (hj : 6*a^2 ≤ side n - i) (x : Coord n) :
    |gamma c n n x i| ≤ capV c / (a:ℝ)^3 := by
  have h : 0 < a^2 := by positivity
  exact le_of_tendsto (cut_limit hc x (i:Coord n)).abs (clock_bound hc ha hi hj (by omega) x)

theorem mirror (hc : 0 ≤ c) (hi : 0 < i) (hn : i < side n) (x : Coord p) :
    gamma c p n x (↑(side n-i:ℕ)) = gamma c p n x (↑i) := by
  refine tendsto_nhds_unique (cut_limit hc x _) ((cut_limit hc x (i:Coord n)).congr'
    (Eventually.of_forall fun k => ?_))
  have h := symmetry c k 0 x i (side n-i)
  rw [trace_id hc (by omega : side n = i+(side n-i)) hi (by omega),
    trace_id hc (by omega : side n = (side n-i)+i) (by omega) hi] at h
  exact mul_right_cancel₀ (freeZ_pos ..).ne' h

end Cut


end Clock
end Half
