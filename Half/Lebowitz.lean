module

public import Half.Pauli
public import QXY.FourPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A four-point upper bound from charge conservation and three crossed Ginibre inequalities. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

open Matrix NormedSpace

variable {n : ℕ} {c A : ℝ} {x y z w : Site n}

theorem even_four (m : ℕ) (c : ℝ) (x y z w : Site n) :
    timeTrace c 0 (sx m x * sx m y) (sx m z * sx m w) +
    timeTrace c 0 (sx m x * sx m y) (sr m z * sr m w) +
    timeTrace c 0 (sx m x * sr m y) (sx m z * sr m w) +
    timeTrace c 0 (sx m x * sr m y) (sr m z * sx m w) = 0 := by
  have hp (i : Site n) := time_zero c 0 (raise_grade m i)
    ((raise_grade m y).mul ((raise_grade m z).mul (raise_grade m w))) (by decide)
  have h₁ := time_zero c 0 (lower_grade m x)
    ((raise_grade m y).mul ((raise_grade m z).mul (raise_grade m w))) (by decide)
  have h₂ := time_zero c 0 (raise_grade m x)
    ((lower_grade m y).mul ((lower_grade m z).mul (lower_grade m w))) (by decide)
  have h₃ := time_zero c 0 (lower_grade m x)
    ((lower_grade m y).mul ((lower_grade m z).mul (lower_grade m w))) (by decide)
  have h₀ := hp x
  simp only [timeTrace,fourTrace,evol_zero,mul_one,sx,sr,add_mul,mul_add,sub_mul,mul_sub,
    trace_add,trace_sub,Matrix.mul_assoc] at h₀ h₁ h₂ h₃ ⊢
  linarith only [h₀,h₁,h₂,h₃]

theorem pair_trace_eq (c : ℝ) (x y : Site n) :
    obs c (gridNet n n) (px x * px y) = equalCorr 0 c x y * part 0 n c := by
  have he (a : Site n) : px a = complexify (sx 0 a) := by
    rw [px,site_spin_up,site_spin_down,sx,map_add]
  change (exp (boxGen 0 c n n) * (px x * px y)).trace.re = _
  rw [boxGen_square,he,he,← complexify_exp,← map_mul,← map_mul,complexify_trace,
    Complex.ofReal_re,equal_part]
  rfl

theorem four_trace_eq (c : ℝ) (x y z w : Site n) :
    obs c (gridNet n n) ((px x * px y)*(px z * px w)) =
      timeTrace c 0 (sx 0 x * sx 0 y) (sx 0 z * sx 0 w) := by
  have he (a : Site n) : px a = complexify (sx 0 a) := by
    rw [px,site_spin_up,site_spin_down,sx,map_add]
  change (exp (boxGen 0 c n n) * ((px x * px y)*(px z * px w))).trace.re = _
  rw [boxGen_square,← complexify_exp]
  simp only [he,← map_mul,complexify_trace,Complex.ofReal_re,timeTrace,fourTrace,evol_zero,mul_one]
  simp only [Matrix.mul_assoc]
  rfl

theorem four_upper (hc : 0 ≤ c) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (h₁ : equalCorr 0 c x z ≤ A) (h₂ : equalCorr 0 c x w ≤ A)
    (h₃ : equalCorr 0 c y z ≤ A) (h₄ : equalCorr 0 c y w ≤ A) :
    obs c (gridNet n n) ((px x * px y)*(px z * px w)) ≤
      (equalCorr 0 c x y * equalCorr 0 c z w + 2*A^2) * part 0 n c := by
  have hxy : corr 0 c 0 x y ≤ equalCorr 0 c x y := le_rfl
  have hzr : corr 0 c 0 z w ≤ equalCorr 0 c z w := le_rfl
  have h₅ := crossed_lower hc (le_refl 0) hxy hzr
  have h₆ := crossed_lower hc (le_refl 0) h₁ h₄
  have h₇ := crossed_lower hc (le_refl 0) h₂ h₃
  have h₈ := even_four 0 c x y z w
  have he : timeTrace c 0 (sx 0 x * sr 0 z) (sr 0 w * sx 0 y) =
      timeTrace c 0 (sx 0 x * sx 0 y) (sr 0 z * sr 0 w) := by
    simp only [timeTrace,fourTrace,evol_zero,mul_one,Matrix.mul_assoc]
    rw [← xr_comm 0 hyw,← Matrix.mul_assoc (sr 0 z),← xr_comm 0 hyz,Matrix.mul_assoc]
  rw [he,add_zero] at h₅
  rw [← xr_comm 0 hzw,add_zero] at h₆
  rw [add_zero] at h₇
  rw [four_trace_eq]
  linarith only [h₅,h₆,h₇,h₈]

end Half
