module

public import Half.ArcScale
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From the quarter turn on a rectangle to the actual variance on any square. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Arcs

open Matrix

variable {Ω Λ X : Type} [Fintype X] [DecidableEq X]


open Real
variable {c b : ℝ}

theorem share_diff (t : ℝ) : HasDerivAt share (sin (t/2)) t := by
  convert ((((hasDerivAt_id' t).div_const 2).cos).const_sub 1).const_mul 2 using 1
  all_goals first | rfl | ring

theorem share_curve (u : ℝ) :
    Curvature (fun t => 1 - exp (-(share t * u))) (u/2) := by
  have hd (t) := ((share_diff t).mul_const u).neg.exp
  refine ⟨by simp [share],fun t => -(exp (-(share t*u)) * -(sin (t/2)*u)),
    by simp,fun t => (hd t).const_sub 1,?_⟩
  convert ((hd 0).mul ((((hasDerivAt_id' (0:ℝ)).div_const 2).sin).mul_const u).neg).neg using 1
  simp [share]; ring

def windVar (c : ℝ) (n p : ℕ) :=
  Clock.response c (fun e : Edge n p => if seamX e then 1 else 0)

theorem wind_curve (c : ℝ) (n p : ℕ) :
    Curvature (fun t => 1 - boxZ 0 c n p t 0 / freeZ 0 c n p) (windVar c n p) := by
  unfold windVar
  convert Clock.curve c (fun e : Edge n p => if seamX e then 1 else 0) using 1
  funext t
  rw [Clock.loss,boxZ]
  congr 4
  funext e
  simp [angles]

theorem wind_square (b : ℝ) (hb : 0 ≤ b) (n : ℕ) (i : Bool) :
    windVar (b/2) n n = stiff b n i := by
  have h := curvature_U (J := 1/2) (β := b) (by positivity) 0 n i
  have he : angleLoss 0 n (1/2) b i = fun t => 1 - boxZ 0 (b/2) n n t 0 / freeZ 0 (b/2) n n := by
    funext t
    rw [angleLoss,square_box,square_free,mul_one_div]
  rw [he] at h
  have g := wind_curve (b/2) n n
  exact le_antisymm (g.compare h fun _ => le_rfl) (h.compare g fun _ => le_rfl)

theorem wind_lower (hc : 0 ≤ c) (n p : ℕ) : work c n p / 2 ≤ windVar c n p := by
  apply curvature_compare (share_curve _) (wind_curve ..)
  have hh : Continuous (fun t : ℝ => cos (t/2)) := by fun_prop
  filter_upwards [hh.continuousWithinAt.tendsto.eventually (lt_mem_nhds
    (show 1/2 < cos ((0:ℝ)/2) by norm_num))] with t ht
  exact sub_le_sub_left (work_le hc n p ht.le) _

theorem wind_double (hc : 0 ≤ c) (n p : ℕ) :
    ratio 0 c n p * work c (twice n) p ≤ windVar c n p := by
  have h := ((wind_curve c (twice n) p).dilate 2).scale (ratio 0 c n p)
  have g := (wind_curve c n p).scale 2
  have he := h.compare g (fun t => ratio_loss_linear hc 0 n p t 0)
  linarith only [he,mul_le_mul_of_nonneg_left (wind_lower hc (twice n) p) (ratio_pos 0 c n p).le]

theorem logarithmic (hc : 0 ≤ c) (n p : ℕ) :
    exp (-(4 * windVar c n p)) * work c (twice n) p ≤ windVar c n p := by
  have hu : 0 ≤ work c (twice n) p := log_nonneg
    ((one_le_div (boxZ_pos ..)).mpr (boxZ_le hc ..))
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hu) (wind_double hc n p)
  have hz := ratio_lower hc 0 n p
  rw [dropX,sub_sub_cancel,← work_ratio,← exp_nat_mul] at hz
  apply le_trans _ hz
  apply exp_le_exp.mpr
  push_cast
  linarith only [wind_lower hc n p]

end Arcs
end Half
