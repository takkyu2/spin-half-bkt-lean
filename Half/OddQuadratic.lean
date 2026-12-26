module

public import Half.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A uniform quadratic estimate and a localization of the two test vectors. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Form

open Matrix
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {A B T : Mat I ℝ}
  {x y s t r c d : ℝ} {u v w z : I → ℝ} {m n : ℕ}


section
omit [DecidableEq I]

structure Profile (T L Q : Mat I ℝ) : Prop where
  start : Polar.Square T
  short : Bdd T 1
  skew : Lᵀ = -L
  symm : Qᵀ = Q
  linear : Bdd L 100
  quad : Bdd Q 100

variable {L Q : Mat I ℝ}

def Small (x : ℝ) := x ≤ 1/10^6

theorem Small.le (h : Small x) : x ≤ 1 := le_trans h (by norm_num)

theorem Profile.error (h : Profile T L Q) (ht : Taylor A T L Q x)
    (hx : 0 ≤ x) (h₁ : x ≤ 1) (w z : I → ℝ) :
    |pair A w z x - (read w T w + x^2 * slope T L Q w z)| ≤
      20000*x^3 * (size w + x*size z) :=
  ht.eval h.start h.skew h.symm h.quad hx h₁ w z

theorem Profile.tight (h : Profile T L Q) (ht : Taylor A T L Q x)
    (hx : 0 ≤ x) (hs : Small x) (w z : I → ℝ) :
    pair A w z x ≤ read w T w + (3*10^5)*x^2*size w + x^2*size z/4 := by
  have hh := (abs_le.mp (h.error ht hx hs.le w z)).2
  have hb := slope_le h.start h.linear h.quad w z
  have h₀ := mul_le_of_le_one_left (size_nn z) hs.le
  unfold Small at hs
  have hu := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ x^2)
  linarith only [hh,mul_le_mul_of_nonneg_left h₀ (pow_nonneg hx 3),mul_le_mul_of_nonneg_left hb (sq_nonneg x),
    mul_le_mul_of_nonneg_right hu (add_nonneg (size_nn w) (size_nn z)),
    mul_nonneg (sq_nonneg x) (size_nn w),mul_nonneg (sq_nonneg x) (size_nn z)]

theorem Profile.penalty (h : Profile T L Q) (ht : Taylor A T L Q x)
    (hx : 0 ≤ x) (hs : Small x) (w z : I → ℝ) :
    pair A w z x ≤ read w T w + 10^10*x^2*size w + x^2*size z/4 := by
  linarith only [h.tight ht hx hs w z,mul_nonneg (sq_nonneg x) (size_nn w)]

theorem Profile.first (h : Profile T L Q) (ht : Taylor A T L Q x)
    (hx : 0 < x) (hs : Small x) :
    Bdd A (Real.exp (10^10*x^2)) := by
  apply paired _ hx
  intro w z
  refine (h.penalty ht hx.le hs w z).trans ?_
  have hw := size_nn w
  have hz := mul_nonneg (sq_nonneg x) (size_nn z)
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (add_nonneg hw hz))
  linarith only [h.short.diag w,hz,mul_nonneg (sq_nonneg x) hz]

theorem Profile.concentration (h : Profile T L Q) (ht : Taylor A T L Q x)
    (hx : 0 < x) (hs : Small x) (he : size w + x^2*size z ≤ pair A w z x) :
    size z ≤ 500000 * size w := by
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hx)).mp
  linarith only [he,h.tight ht hx.le hs w z,h.short.diag w,
    mul_nonneg (sq_nonneg x) (size_nn w)]

end

end Form
end Half
