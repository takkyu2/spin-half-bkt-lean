module

public import Half.OddQuadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-! Removing the additive pressure error without multiplying the quadratic coefficient. -/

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


theorem scalar {W Z P D X Y : ℝ} (hw : 0 ≤ W) (hz : 0 ≤ Z) (hz' : Z ≤ 500000 * W)
    (hp : P ≤ W) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hx : 0 < x) (hxy : x ≤ y) (hs : Small y)
    (h₁ : |X - (P+x^2*D)| ≤ 20000*x^3 * (W+x*Z))
    (h₂ : |Y - (P+y^2*D)| ≤ 20000*y^3 * (W+y*Z))
    (hb : Y ≤ Real.exp (y^3+d*y^2) * (W+y^2*Z)) :
    X ≤ Real.exp ((d+10^5*y)*x^2) * (W+x^2*Z) := by
  have hy := hx.trans_le hxy
  have hu : y ≤ 1/4 := le_trans hs (by norm_num)
  have h₀ := sq_nonneg y
  have hh : y^3 + d*y^2 ≤ 2*y^2 := by
    linarith only [h₀,mul_le_mul_of_nonneg_right hu h₀, mul_le_mul_of_nonneg_right hd' h₀]
  have hη : 0 ≤ y^3+d*y^2 := by positivity
  have he : Real.exp (y^3+d*y^2) ≤ 1+d*y^2+5*y^3 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := y^3+d*y^2)
      (by rw [abs_of_nonneg hη]; nlinarith [hh])
    have ht := pow_le_pow_left₀ hη hh 2
    linarith only [(abs_le.mp h).2,ht,
      mul_le_mul_of_nonneg_right hs.le (pow_nonneg hy.le 3)]
  have hw' : 0 ≤ W + y^2*Z := by positivity
  have ht : y*Z ≤ W/2 := by
    have hu : y ≤ 1/10^6 := hs
    linarith only [mul_le_mul_of_nonneg_right hu hz,hz']
  have ht' := (mul_le_mul_of_nonneg_right hxy hz).trans ht
  have e₁ : Y ≤ W+y^2*(d*W+Z)+10*y^3*W := by
    refine hb.trans ((mul_le_mul_of_nonneg_right he hw').trans ?_)
    have h₅ := pow_le_pow_of_le_one hy.le hs.le (by decide : 4 ≤ 5)
    linarith only [mul_le_mul_of_nonneg_right h₅ hz,
      mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ y^3),
      mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ y^4*Z),
      show 0 ≤ y^3*W by positivity]
  have e₂ : P+y^2*D ≤ W+y^2*(d*W+Z)+40000*y^3*W := by
    linarith only [e₁,(abs_le.mp h₂).1,mul_le_mul_of_nonneg_left ht
      (by positivity : 0 ≤ y^3),show 0 ≤ y^3*W by positivity]
  have e₃ : P+x^2*D ≤ W+x^2*(d*W+Z)+40000*y*x^2*W := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hy)).mp
    linarith only [mul_le_mul_of_nonneg_left e₂ (sq_nonneg x),
      mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr (pow_le_pow_left₀ hx.le hxy 2))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _)
    (by positivity : 0 ≤ W+x^2*Z))
  linarith only [e₃,(abs_le.mp h₁).2,mul_le_mul_of_nonneg_left ht'
    (by positivity : 0 ≤ x^3),mul_le_mul_of_nonneg_right hxy (by positivity : 0 ≤ x^2*W),
    show 0 ≤ y*x^2*W by positivity,show 0 ≤ (d+10^5*y)*x^4*Z by positivity]

omit [DecidableEq I] in
theorem Profile.improve {L Q : Mat I ℝ} (h : Profile T L Q)
    (ht : Taylor A T L Q x) (hu : Taylor B T L Q y)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hx : 0 < x) (hxy : x ≤ y) (hs : Small y)
    (hb : Bdd B (Real.exp (y^3+d*y^2))) :
    Bdd A (Real.exp ((d+10^5*y)*x^2)) := by
  apply paired _ hx
  intro w z
  rcases le_total (pair A w z x) (size w+x^2*size z) with he|he
  · exact he.trans (le_mul_of_one_le_left (add_nonneg (size_nn _)
      (mul_nonneg (sq_nonneg _) (size_nn _))) (Real.one_le_exp (by have := hx.trans_le hxy; positivity)))
  exact scalar (size_nn w) (size_nn z) (h.concentration ht hx (le_trans hxy hs) he)
    (by simpa using h.short.diag w) hd hd' hx hxy hs (h.error ht hx.le (hxy.trans hs.le) w z)
    (h.error hu (hx.le.trans hxy) hs.le w z) (hb.pair w z y)

end Form
end Half
