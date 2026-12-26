module

public import Half.ArcCurvature
public import Half.LongWave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite quarter-turn costs sufficient for quantitative stiffness and zero mass. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY


open Real Arcs

variable {d b u : ℝ}

theorem log_test (hb : 0 < b) (hd : 0 < d) (hs : 1 ≤ d^6*b) (hl : 840 ≤ log b)
    (h : exp (-(4*u)) * (d*b) ≤ u) : log b / 5 ≤ u := by
  have hu : 0 < u := lt_of_lt_of_le (by positivity) h
  have h₁ := log_le_log (by positivity) h
  rw [log_mul (exp_pos _).ne' (by positivity),log_exp,log_mul hd.ne' hb.ne'] at h₁
  have h₂ := log_nonneg hs
  rw [log_mul (by positivity) hb.ne',log_pow] at h₂
  have h₃ := log_le_sub_one_of_pos (show 0 < u/8 by positivity)
  rw [log_div hu.ne' (by norm_num)] at h₃
  norm_num at h₂
  linarith only [h₁,h₂,h₃,hl,log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num)]

def coldBoxes (b d : ℝ) :=
  (∀ᶠ j in atTop, d*b ≤ work (b/2) (2*j) (2*j)) ∧
  (∀ᶠ n in atTop, d*b ≤ work (b/2) (twice n) n)

theorem cold_even (hb : 0 < b) (h : coldBoxes b d) (i : Bool) :
    ∀ᶠ j : ℕ in atTop, d/2*b ≤ stiff b (2*j) i := by
  filter_upwards [h.1] with j hj
  rw [← wind_square b hb.le]
  linarith only [wind_lower (show 0 ≤ b/2 by positivity) (2*j) (2*j),hj]

theorem cold_zero (hb : 0 < b) (hd : 0 < d) (h : coldBoxes b d) : μ b = 0 := by
  by_contra he
  have hp : 0 < μ b := (mass_nonneg (by norm_num) hb ..).lt_of_ne (Ne.symm he)
  have hv := (massive_vanish (by norm_num) hb hp).comp Clock.ev_cofinal
  obtain ⟨j,hj,he'⟩ := ((cold_even hb h false).and
    (hv.eventually_lt_const (show 0 < d/2*b by positivity))).exists
  exact he'.not_ge hj

theorem stiffness_estimates (hb : 0 < b) (hd : 0 < d) (hs : 1 ≤ d^6*b) (hl : 840 ≤ log b)
    (h : coldBoxes b d) (i : Bool) :
    d/2 ≤ liminf (fun j : ℕ => stiff b (2*j) i / b) atTop ∧
    d/2 < Clock.tr b / b ∧
    log b/5 ≤ liminf (fun n : ℕ => stiff b n i) atTop := by
  have hz := cold_zero hb hd h
  have h₁ := cold_even hb h i
  have hu := isBoundedUnder_of_eventually_le (u := fun j : ℕ => stiff b (2*j) i)
    (f := atTop) (Eventually.of_forall fun j => kinetic hb.le (2*j) i)
  refine ⟨le_liminf_of_le ?_ (h₁.mono fun j hj => (le_div_iff₀ hb).mpr hj),
    (lt_div_iff₀ hb).mpr ?_,le_liminf_of_le ?_ ?_⟩
  · exact (isBoundedUnder_of_eventually_le (a := (b/2)/b) (Eventually.of_forall
      fun j => div_le_div_of_nonneg_right (kinetic hb.le (2*j) i) hb.le)).isCoboundedUnder_ge
  · exact (le_liminf_of_le hu.isCoboundedUnder_ge h₁).trans_lt
      ((Clock.even_bounds hb hz i).2.trans_lt (Clock.separation hb hz i))
  · exact (isBoundedUnder_of_eventually_le (Eventually.of_forall
      fun n => kinetic hb.le n i)).isCoboundedUnder_ge
  filter_upwards [h.2] with n hn
  rw [← wind_square b hb.le]
  exact log_test hb hd hs hl ((mul_le_mul_of_nonneg_left hn (exp_pos _).le).trans
    (logarithmic (by positivity) n n))

end Half
