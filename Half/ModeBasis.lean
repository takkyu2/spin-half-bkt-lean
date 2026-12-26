module

public import Half.ModeGamma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two real quadratures, with no choice of representatives of complex-conjugate pairs. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half



namespace Modes

open scoped ComplexConjugate

variable {n K : ℕ} {x : ℝ}

variable [NeZero n]


def φ (k : G n) (t : Bool) (y : G n) : ℝ := if t then (χ k y).im else (χ k y).re

theorem abs_phi (k : G n) (t : Bool) (y : G n) : |φ k t y| ≤ 1 := by
  rw [← χ_norm k y]
  cases t
  · exact Complex.abs_re_le_norm _
  exact Complex.abs_im_le_norm _

theorem phi_pair (k y z : G n) : ∑ t, φ k t y * φ k t z = (χ k (y-z)).re := by
  simp [φ,χ_sub]
  ring

theorem phi_norm (k y : G n) : ∑ t, φ k t y^2 = 1 := by
  simp only [sq,phi_pair,sub_self,χ_zero,Complex.one_re]

theorem phi_adj (k y : G n) (b : Bool) :
    ∑ t, φ k t y * φ k t (y+step b) = axis k b := by
  rw [phi_pair,show y-(y+step b) = -step b by abel,χ_neg,Complex.conj_re]
  rfl

theorem phi_dir (k y : G n) (t b : Bool) :
    φ k t (y+step b) + φ k t (y-step b) = 2 * axis k b * φ k t y := by
  have he := congrArg (χ k y * ·) (ex_pair k b)
  simp only [mul_add,← χ_add,← sub_eq_add_neg] at he
  cases t
  · have hu := congrArg Complex.re he
    simp [φ] at hu ⊢
    linarith
  have hu := congrArg Complex.im he
  simp [φ] at hu ⊢
  linarith

theorem phi_lap (k y : G n) (t : Bool) :
    ∑ b, ((φ k t y - φ k t (y+step b)) + (φ k t y - φ k t (y-step b))) =
      4 * (1-γ k) * φ k t y := by
  rw [Fintype.sum_bool,γ]
  linarith only [phi_dir k y t true,phi_dir k y t false]

theorem phi_diff (k y : G n) (b : Bool) :
    ∑ t, (φ k t y - φ k t (y+step b))^2 = 2*(1-axis k b) := by
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,phi_norm,mul_assoc,← Finset.mul_sum,phi_adj]
  ring

theorem phi_price (k y : G n) :
    ∑ b, ∑ t, (φ k t y - φ k t (y+step b))^2 = 4*(1-γ k) := by
  rw [Fintype.sum_bool,phi_diff,phi_diff,γ]
  ring

theorem phi_orth (y z : G n) :
    ∑ k : G n, ∑ t, φ k t y * φ k t z = if y = z then (n:ℝ)^2 else 0 := by
  simp only [phi_pair,← Complex.re_sum,orthogonal,sub_eq_zero]
  split <;> simp [sq]

end Modes
end Half
