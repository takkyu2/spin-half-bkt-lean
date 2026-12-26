module

public import Half.Azimuth
public import Half.SineError
public import Half.SignalCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! The rotation one-form with cutoff near the origin. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Phase

open Real

variable {x y t s r : ℝ}


def cut (x : ℝ) := max (-max (-x) (-1)) (-1)

theorem cut_abs (x : ℝ) : |cut x| ≤ 1 := by
  rw [abs_le,cut]
  exact ⟨le_max_right .., max_le (by linarith [le_max_right (-x) (-1)]) (by norm_num)⟩

theorem cut_id (h : |x| ≤ 1) : cut x = x := by
  unfold cut
  rw [max_eq_left (by linarith [(abs_le.mp h).2] : -1 ≤ -x),neg_neg,
    max_eq_left (abs_le.mp h).1]

theorem cut_diff (x y : ℝ) : |cut x-cut y| ≤ |x-y| := by
  refine le_trans (abs_max_sub_max_le_abs ..) ?_
  rw [neg_sub_neg,abs_sub_comm]
  exact (abs_max_sub_max_le_abs ..).trans (by rw [neg_sub_neg,abs_sub_comm])

def denom (u : V) := max (cut (u false)^2 + cut (u true)^2) (1/100000)

variable (u v : V) (b : Bool)

theorem denom_lb : 1/100000 ≤ denom u := le_max_right ..

theorem denom_pos : 0 < denom u := lt_of_lt_of_le (by norm_num) (denom_lb u)

def scaleV (b : Bool) (u : V) := cut (u (!b)) / denom u


theorem scale_bound : |scaleV b u| ≤ 100000 := by
  rw [scaleV,abs_div,abs_of_pos (denom_pos _),div_le_iff₀ (denom_pos _)]
  linarith [denom_lb u,cut_abs (u (!b))]


theorem ratio_max (x y : ℝ) :
    0 ≤ (max x (1/100000)-max y (1/100000)) *
      (x / max x (1/100000) - y / max y (1/100000)) := by
  have he (v : ℝ) : 0 < max v (1/100000) := lt_of_lt_of_le (by norm_num) (le_max_right ..)
  have hf (v : ℝ) : v / max v (1/100000) ≤ 1 := (div_le_one (he _)).mpr (le_max_left ..)
  rcases lt_trichotomy (max x (1/100000)) (max y (1/100000)) with h|h|h
  · apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le)
    have hh : y / max y (1/100000) = 1 := by
      have hy : 1/100000 < y := by cases max_choice y (1/100000) <;> linarith [le_max_right x (1/100000)]
      rw [max_eq_left hy.le,div_self (by linarith)]
    rw [hh]; exact sub_nonpos.mpr (hf _)
  · rw [h,sub_self,zero_mul]
  apply mul_nonneg (sub_nonneg.mpr h.le)
  have hh : x / max x (1/100000) = 1 := by
    have hx : 1/100000 < x := by cases max_choice x (1/100000) <;> linarith [le_max_right y (1/100000)]
    rw [max_eq_left hx.le,div_self (by linarith)]
  rw [hh]; exact sub_nonneg.mpr (hf _)

theorem inversion :
    ((scaleV false u-scaleV false v)^2 + (scaleV true u-scaleV true v)^2) *
        (denom u * denom v) ≤
      (cut (u false)-cut (v false))^2 + (cut (u true)-cut (v true))^2 := by
  let N (w : V) := cut (w false)^2 + cut (w true)^2
  have h : 0 ≤ (denom u-denom v)*(N u/denom u-N v/denom v) :=
    ratio_max (N u) (N v)
  rw [← sub_nonneg]
  refine le_trans h (le_of_eq ?_)
  have hp := denom_pos u
  have hq := denom_pos v
  simp only [N,scaleV,Bool.not_false,Bool.not_true]
  field_simp
  ring

theorem scale_diff :
    (scaleV b u-scaleV b v)^2 ≤ 10^10 * ∑ i, (u i-v i)^2 := by
  have hh (x y : ℝ) : (cut x-cut y)^2 ≤ (x-y)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (cut_diff x y) 2
  have he : (scaleV b u-scaleV b v)^2 ≤
      (scaleV false u-scaleV false v)^2 + (scaleV true u-scaleV true v)^2 := by
    cases b <;> simp [sq_nonneg]
  have ht := (mul_le_mul he
    (mul_le_mul (denom_lb u) (denom_lb v) (by norm_num) (denom_pos u).le)
    (by norm_num) (by positivity)).trans ((inversion u v).trans
      (add_le_add (hh ..) (hh ..)))
  rw [Fintype.sum_bool]
  linarith only [ht]

end Phase

end Sheet
end Half
