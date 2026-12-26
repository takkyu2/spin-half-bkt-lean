module

public import Half.MaskedCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The joint law of the commuting measurements and its exponentially tilted state. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Polar

open Matrix NormedSpace
open scoped Matrix

variable {X Y E I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [Fintype I] [DecidableEq I] {n p : ℕ} {b r : ℝ}


def law (g : Net E X) (r : ℝ) (m : X → Bool) (i : State X) :=
  let Z := exp (r • mask m (exchange g))
  Z i i / Z.trace

theorem law_nn (g : Net E X) (r : ℝ) (m : X → Bool) (i : State X) : 0 ≤ law g r m i :=
  div_nonneg ((Square.thermal ((mask_symm g m).smul r)).nn i)
    (exp_pos ((mask_symm g m).smul r)).le

theorem law_sum (g : Net E X) (r : ℝ) (m : X → Bool) : ∑ i, law g r m i = 1 := by
  simp only [law,← Finset.sum_div]
  exact div_self (exp_pos ((mask_symm g m).smul r)).ne'

def tilt (g : Net E X) (r : ℝ) (m : X → Bool) (f : State X → ℝ) :=
  ∑ i, law g r m i * Real.exp (2*f i)

def shiftedState (g : Net E X) (r : ℝ) (m : X → Bool) (f : State X → ℝ) :=
  mask m (post (mask m (exchange g)) (screen f) r)

theorem twice_exp (x : ℝ) : Real.exp (2*x) = Real.exp x * Real.exp x := by
  rw [two_mul,Real.exp_add]

theorem tilt_prob (g : Net E X) (r : ℝ) (m : X → Bool) (f : State X → ℝ) :
    tilt g r m f = prob (mask m (exchange g)) (screen f) r := by
  rw [prob,sand_tr]
  simp only [tilt,law,screen,diagonal_transpose,diagonal_mul_diagonal,trace,diag_apply,
    Matrix.mul_diagonal,Finset.sum_div,div_mul_eq_mul_div,twice_exp]

theorem read_d (A : Mat I ℝ) (v : I → ℝ) :
    read A (diagonal v) = ∑ i, A i i * v i := by
  simp only [read,trace,diag_apply,Matrix.mul_diagonal]

variable {m : X → Bool} {g : Net E X} {f : State X → ℝ} {a : E → ℝ} {w : ℝ}

theorem tilted_read (h : 0 < tilt g r m f) (V : State X → ℝ) :
    tilt g r m f * read (shiftedState g r m f) (mask m (diagonal V)) =
      ∑ i, law g r m i * Real.exp (2*f i) * V i := by
  rw [tilt_prob] at h
  let P := exp (r • mask m (exchange g))
  let S := sandwich (screen f) P
  have hz : 0 < P.trace := exp_pos ((mask_symm g m).smul r)
  have hs : S.trace ≠ 0 := by
    change 0 < S.trace / P.trace at h
    rw [lt_div_iff₀ hz,zero_mul] at h
    exact h.ne'
  rw [tilt_prob,shiftedState,mask_read,undo,post,read_norm,prob]
  change S.trace / P.trace * (read S _ / S.trace) = _
  rw [div_mul_div_comm,mul_comm P.trace,mul_div_mul_left _ _ hs,read_d,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [S,sandwich,screen,diagonal_transpose,Matrix.mul_diagonal,Matrix.diagonal_mul,
    law,twice_exp,P]
  ring

theorem tilted_lower (h : Real.exp (-w) ≤ tilt g r m f) :
    -w ≤ 2 * read (shiftedState g r m f) (mask m (diagonal f)) := by
  have hp := (Real.exp_pos _).trans_le h
  have he (i : State X) : law g r m i * Real.exp (2*f i) * (-w - 2*f i + 1) ≤
      law g r m i * Real.exp (-w) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (law_nn ..)
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,add_sub_cancel]
  have hh := sum_le_sum (s := univ) fun i _ => he i
  simp only [mul_add,mul_sub,mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, law_sum, one_mul] at hh
  rw [← mul_le_mul_iff_right₀ hp,← mul_assoc,mul_comm (tilt ..) 2,mul_assoc,tilted_read hp]
  simp only [mul_left_comm (law _ _ _ _ * _) (2 : ℝ),← Finset.mul_sum] at hh
  unfold tilt at *
  linarith

theorem tilted_available (hr : 0 ≤ r) (k : Lips g f a) (hf : ∀ i, f i ≤ 0)
    (h : Real.exp (-w) ≤ tilt g r m f) :
    Available (exchange g) r (r * price a + w) (shiftedState g r m f) := by
  have he : Small (screen f) := by
    refine small_d _ fun i => ?_
    rw [sq,← Real.exp_add,Real.exp_le_one_iff]
    exact add_nonpos (hf i) (hf i)
  rw [tilt_prob] at h
  have hh := (available (mask_symm g m) hr he h (k.est m r)).reframe m
  rw [undo] at hh
  exact hh

end Polar
end Half
