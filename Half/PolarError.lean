module

public import Half.Azimuth
public import Half.SineError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Exact dot and wedge identities and the error in the wedge approximation. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Phase

open Real

variable {x y t s r : ℝ}


def gap (u v : V) := ∑ b, (u b-v b)^2
def wedge (u v : V) := u false*v true-u true*v false

variable (u v : V) (i j : ZMod 4) (b : Bool)

theorem dot_eq :
    len u * len v * cos (rad (inc u v i j b)) = u false*v false+u true*v true := by
  have he := congrArg Real.Angle.cos (inc_match u v i j b)
  rw [Real.Angle.cos_coe,Real.Angle.cos_coe] at he
  rw [he,cos_sub,← cos_ref u i,← cos_ref v j,← sin_ref u i,← sin_ref v j]
  ring

theorem wedge_eq :
    len u * len v * sin (rad (inc u v i j b)) = wedge u v := by
  have he := congrArg Real.Angle.sin (inc_match u v i j b)
  rw [Real.Angle.sin_coe,Real.Angle.sin_coe] at he
  rw [he,sin_sub,wedge,← cos_ref u i,← cos_ref v j,← sin_ref u i,← sin_ref v j]
  ring

theorem gap_eq : gap u v = (len u-len v)^2+2*len u*len v*(1-cos (rad (inc u v i j b))) := by
  rw [gap,Fintype.sum_bool,sub_sq (len u),len_sq,len_sq]
  linarith only [dot_eq u v i j b]

theorem gap_nn : 0 ≤ gap u v := sum_nonneg fun _ _ => sq_nonneg _

theorem inc_abs : |inc u v i j b| ≤ 2 := chord_abs ..

theorem wedge_error :
    |len u ^ 2 * inc u v i j b - 2/π * wedge u v| ≤ 200 * gap u v := by
  have h₁ : |rad (inc u v i j b)| ≤ π := by
    rw [rad,abs_mul,abs_of_pos (by positivity : 0 < π/2)]
    nlinarith [inc_abs u v i j b,pi_pos]
  have he := direct_error (norm_nonneg (disk u)) (norm_nonneg (disk v)) h₁ (gap_eq u v i j b)
  change |len u ^ 2 * _ - len u * len v * _| ≤ _ at he
  rw [wedge_eq] at he
  have ht := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2/π)
  rw [← abs_of_pos (by positivity : 0 < 2/π),← abs_mul,abs_of_pos (by positivity : 0 < 2/π),
    mul_sub,mul_left_comm _ (len u ^ 2),← count,count_rad] at ht
  exact ht.trans (mul_le_of_le_one_left (mul_nonneg (by norm_num) (gap_nn u v))
    ((div_le_one pi_pos).mpr (by linarith [pi_gt_three])))

end Phase

end Sheet
end Half
