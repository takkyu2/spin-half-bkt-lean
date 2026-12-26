module

public import QXY.Transition
public import QXY.AngleLaw
public import QXY.Statements
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Strict, volume-independent improvement to the quarter-angle test. The negative
square in the second cover is essential here. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

variable {m n : ℕ} {J β c : ℝ} {i : Bool}

theorem threshold_window : 179/1000 < alpha ∧ alpha < 897/5000 := by
  have h := alpha_spec
  constructor
  · by_contra! he
    have h₁ : (1-(179:ℝ)/1000)^2 ≤ (1-alpha)^2 := by nlinarith
    have h₂ := mul_le_mul_of_nonneg_right he (sq_nonneg (1-alpha))
    have h₃ := sq_nonneg ((1-alpha)^2 - (1-(179:ℝ)/1000)^2)
    linarith only [h₁,h₂,h₃,h.2.2]
  · by_contra! he
    linarith only [he,threshold_coeff h he]

theorem sharper_doubling (hc : 0 ≤ c) (m : ℕ) :
    doubleRatio m c n * dropX m c (twice n) (twice n) ≤
      2 * (ratio m c n n * dropX m c (twice n) n) -
        (ratio m c n n * dropX m c (twice n) n)^2 := by
  have h := ratio_cross hc m n (twice n)
  rw [dropY_swap,dropY_swap] at h
  have h' := mul_le_mul_of_nonneg_left h (ratio_pos m c n n).le
  have h'' := mul_nonneg (mul_nonneg (ratio_pos m c n n).le
    (sub_nonneg.mpr (ratio_le hc m n n))) (sq_nonneg (dropX m c (twice n) n))
  rw [doubleRatio]
  linarith only [h',h'']

theorem strict_even (hJ : 0 < J) (hβ : 0 < β) (h : mass m J β i = 0)
    (k : ℕ) (j : Bool) : 897/5000 < D m (2*k) J β j := by
  have hc := (mul_pos hβ hJ).le
  rw [square_drop]
  let n := 2*k
  let a := (897:ℝ)/5000
  let x := dropX m (β*J) n n
  let y := ratio m (β*J) n n * dropX m (β*J) (twice n) n
  let Q := doubleRatio m (β*J) n
  have h₂ : (179:ℝ)/1000 ≤ dropX m (β*J) (twice n) (twice n) := by
    have hh := (mass_zero_iff hJ hβ).mp h (n+2)
    rw [square_drop,show 2*(n+2) = twice n by unfold twice; omega] at hh
    exact threshold_window.1.le.trans hh
  by_contra! he
  have hl := doubleRatio_lower hc he (by norm_num)
  have hQ : (1785:ℝ)/10000 ≤ Q := by unfold Q n; linarith only [hl]
  have hn : Even (side n) := ⟨k+2,by unfold side n; omega⟩
  have hx : x^2 ≤ a^2 :=
    pow_le_pow_left₀ (dropX_range hc ..).1 he 2
  have hy : 2*y ≤ a^2 := by
    unfold y
    rw [← mul_assoc]
    exact (square_loss hc hn m n).trans hx
  have h₃ : 1785/10000 * ((179:ℝ)/1000) ≤ 2*y - y^2 :=
    (mul_le_mul hQ h₂ (by norm_num) (doubleRatio_pos ..).le).trans
      (sharper_doubling hc m)
  have h₄ := sq_nonneg (y-a^2/2)
  unfold a at hy h₄
  linarith only [hy, h₃, h₄]

theorem strict_all (hJ : 0 < J) (hβ : 0 < β) (h : mass m J β i = 0)
    (n : ℕ) (j : Bool) : 91/1000 < U m n J β j := by
  have hc := (mul_pos hβ hJ).le
  by_contra! hu
  have hd := (D_le_U hJ.le hβ.le _ _ _).trans hu
  rw [square_drop] at hd
  have ht := doubleRatio_lower hc hd (by norm_num)
  have hQ : (51:ℝ)/100 ≤ doubleRatio m (β*J) n := by linarith only [ht]
  have hl := (strict_even hJ hβ h (n+2) j).le.trans (D_le_U hJ.le hβ.le _ _ _)
  rw [show 2*(n+2) = twice n by unfold twice; omega] at hl
  have hx := (mul_le_mul hQ hl (by norm_num) (doubleRatio_pos ..).le).trans
    (U_double hc m n j)
  linarith only [hu,hx]

end Half
