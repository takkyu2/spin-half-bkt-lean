module

public import Half.Ray
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Large singular values are compared to the same full-width bare trace. -/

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

variable {L Q D : Mat I ℝ}


omit [DecidableEq I] in
theorem high (hp : Profile T L Q) (ht : Taylor A T L Q x)
    (hx : 0 < x) (hs : Small x) (hu : size u = 1) (hv : size v = 1)
    (he : read u A v = s) (hc : 1/2 ≤ s) :
    let w := (1/2:ℝ) • (u+v)
    1/8 ≤ size w ∧ s ≤ Real.exp (10^11*x^2) * (read w T w / size w) := by
  let w := (1/2:ℝ) • (u+v)
  let z := x⁻¹ • ((1/2:ℝ) • (u-v))
  have h₀ : w + x • z = u := by unfold w z; rw [smul_inv_smul₀ hx.ne']; module
  have h₁ : w - x • z = v := by unfold w z; rw [smul_inv_smul₀ hx.ne']; module
  have ht' := hp.penalty ht hx.le hs w z
  have h₂ := parallelogram w z x
  rw [pair,h₀,h₁,he] at ht'
  rw [h₀,h₁,hu,hv] at h₂
  have hw := size_nn w
  have hz := mul_nonneg (sq_nonneg x) (size_nn z)
  have hr : 10^10*x^2 ≤ (1:ℝ)/8 := by
    unfold Small at hs
    nlinarith only [pow_le_pow_left₀ hx.le hs 2]
  have ha := mul_le_mul_of_nonneg_right hr hw
  have hu' : 1/8 ≤ size w := by linarith only [hc,ht',h₂,hp.short.diag w,ha]
  refine ⟨hu',?_⟩
  have hw' : 0 < size w := by linarith only [hu']
  have hb : size w/4 ≤ read w T w := by linarith only [hc,ht',h₂,ha,hz,hw]
  have h₃ : s*size w ≤ read w T w + 10^10*x^2*size w := by
    have hz' := mul_le_mul_of_nonneg_right hc hz
    linarith only [hz',hz,ht',congrArg (s * ·) h₂]
  change s ≤ _ * (read w T w / size w)
  rw [← mul_div_assoc,le_div_iff₀ hw']
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (square_nn hp.start w))
  linarith only [h₃,mul_le_mul_of_nonneg_left hb (sq_nonneg x),mul_nonneg (sq_nonneg x) hw]

theorem large (hp : Profile T L Q) (ht : Taylor A T L Q x)
    (hx : 0 < x) (hs : Small x) (hu : size u = 1) (hv : size v = 1)
    (he : read u A v = s) (hc : 1/2 ≤ s) (m : ℕ) :
    s^m ≤ Real.exp (10^11*x^2)^m *
      (4*read u (T^m) u + 4*read v (T^m) v) := by
  let w := (1/2:ℝ) • (u+v)
  obtain ⟨hw,hh⟩ := high hp ht hx hs hu hv he hc
  have hw' : 0 < size w := by linarith only [hw]
  refine (pow_le_pow_left₀ (by linarith : 0 ≤ s) hh _).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (jensen hp.start hw' _).trans ?_
  rw [div_le_iff₀ hw']
  have hg := square_pow hp.start m
  have hq := mul_le_mul_of_nonneg_left hw
    (add_nonneg (square_nn hg u) (square_nn hg v))
  linarith only [hq,square_plus hg u v]

end Form
end Half
