module

public import Half.ModeEnergy
public import Half.ModeBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A derivative costs a factor of the square root of the dispersion. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half



namespace Modes

open scoped ComplexConjugate

variable {n K : ℕ} {x : ℝ}

variable [NeZero n]


def slope (k : G n) (t b : Bool) (v : G n → ℝ) :=
  ∑ y, (φ k t y - φ k t (y+step b)) * v y

def divCoef (k : G n) (t : Bool) (v : Bool → G n → ℝ) :=
  ∑ b, slope k t b (v b)

theorem slope_price (k : G n) (v : G n → ℝ) (b : Bool) :
    ∑ t, slope k t b v ^2 = 2*(1-axis k b)*spec k v := by
  have he :
      slope k false b v = (1 - (χ k (step b)).re) * coef k false v +
        (χ k (step b)).im * coef k true v ∧
      slope k true b v = (1 - (χ k (step b)).re) * coef k true v -
        (χ k (step b)).im * coef k false v := by
    simp only [slope,coef,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
    constructor <;> refine sum_congr rfl fun y _ => ?_ <;> simp [φ,χ_add] <;> ring
  rw [spec,Fintype.sum_bool,Fintype.sum_bool,he.1,he.2,axis]
  have hs := Complex.normSq_eq_norm_sq (χ k (step b))
  rw [χ_norm,one_pow,Complex.normSq_apply] at hs
  linarith only [congrArg (fun t => t * (coef k false v^2 + coef k true v^2)) hs]

theorem square_add (a b : ℝ) : (a+b)^2 ≤ 2*(a^2 + b^2) := by nlinarith [sq_nonneg (a-b)]

theorem div_price (k : G n) (v : Bool → G n → ℝ) :
    ∑ t, divCoef k t v ^2 ≤ 4 * ∑ b, (1-axis k b)*spec k (v b) := by
  calc
    _ ≤ ∑ t, 2 * ∑ b, slope k t b (v b)^2 := by
      refine sum_le_sum fun t _ => ?_
      rw [divCoef,Fintype.sum_bool,Fintype.sum_bool]
      exact square_add ..
    _ = _ := by
      rw [← Finset.mul_sum,sum_comm]
      simp only [slope_price,Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring

def norm2 (v : Bool → G n → ℝ) := ∑ b, ∑ y, v b y ^ 2

theorem div_bound (v : Bool → G n → ℝ) (w : G n → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hh : ∀ k b, w k * (1-axis k b) ≤ 2) :
    ∑ k, w k * (∑ t, divCoef k t v ^ 2) ≤ 8 * (n:ℝ)^2 * norm2 v := by
  calc
    _ ≤ ∑ k, ∑ b, 8 * spec k (v b) := by
      refine sum_le_sum fun k _ => (mul_le_mul_of_nonneg_left (div_price k v) (hw k)).trans ?_
      simp only [Finset.mul_sum]
      refine sum_le_sum fun b _ => ?_
      linarith only [mul_le_mul_of_nonneg_right (hh k b) (spec_nn k (v b))]
    _ = _ := by
      rw [sum_comm]
      simp only [← Finset.mul_sum,total,norm2]
      ring

theorem div_raw (v : Bool → G n → ℝ) :
    ∑ k, ∑ t, divCoef k t v ^ 2 ≤ 8 * (n:ℝ)^2 * norm2 v := by
  have hh := div_bound v (fun _ => 1) (fun _ => zero_le_one) (by
    intro k b; linarith [abs_le.mp (abs_axis k b)])
  simpa only [one_mul] using hh

theorem div_smooth (v : Bool → G n → ℝ) (K : ℕ) :
    (K:ℝ) * ∑ k, save K (γ k) * ∑ t, divCoef k t v ^ 2 ≤ 8 * (n:ℝ)^2 * norm2 v := by
  rw [Finset.mul_sum]
  simp only [← mul_assoc]
  refine div_bound v (fun k => K * save K (γ k)) (fun k => mul_nonneg (Nat.cast_nonneg _)
    (save_range K (abs_gamma k)).1) ?_
  intro k b
  have hh : 1-axis k b ≤ 2*(1-γ k) := by
    rw [γ]
    cases b <;> linarith [abs_le.mp (abs_axis k true),abs_le.mp (abs_axis k false)]
  have he := save_range K (abs_gamma k)
  linarith only [he.2.2,mul_le_mul_of_nonneg_left hh (mul_nonneg (Nat.cast_nonneg K) he.1)]

end Modes
end Half
