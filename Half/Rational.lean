module

public import Half.Oscillate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite positive-frequency spectral multiplier is monotone for every even circumference. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

open scoped Matrix
open Cylinder

namespace Wave

variable {N l m i j u : ℕ} {q r : ℝ}


def margin (q : ℝ) := 1 - |Real.cos q|

theorem margin_pos (h : q ∈ Set.Ioo 0 Real.pi) : 0 < margin q := by
  rw [margin,sub_pos,abs_lt]
  constructor
  · simpa only [Real.cos_pi] using Real.cos_lt_cos_of_nonneg_of_le_pi h.1.le le_rfl h.2
  simpa only [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h.2.le h.1

theorem prod_est (a b : ℝ) : 2*|a*b| ≤ a^2 + b^2 := by
  rw [abs_mul]
  nlinarith only [sq_nonneg (|a|-|b|),sq_abs a,sq_abs b]

theorem den_le (a b q : ℝ) : margin q * (a^2+b^2) ≤ den a b q := by
  have he := le_abs_self (a*b*Real.cos q)
  rw [abs_mul] at he
  unfold margin den
  linarith only [he,mul_le_mul_of_nonneg_right (prod_est a b) (abs_nonneg (Real.cos q))]

theorem zero_k (hn : 4 ≤ N) (hi : 1 ≤ i) (hj : i < N) : kernel 0 0 N i = 0 := by
  unfold kernel
  by_cases h : 1 < i
  · rw [zero_pow (by omega : i-1 ≠ 0),zero_mul]
  rw [zero_pow (by omega : N-1-i ≠ 0),mul_zero]

theorem cross_num (a b : ℝ) (hn : Even N) (h : 1 ≤ N) :
    0 ≤ (a^2+b^2)*(a^N+b^N) - 2*a*b*(a*b^(N-1)+b*a^(N-1)) := by
  have hs : 0 ≤ (a^2-b^2)*(a^N-b^N) := by
    obtain ⟨u,hu⟩ := hn
    rw [hu,← two_mul,pow_mul,pow_mul]
    rcases le_total (a^2) (b^2) with ht|ht
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht)
        (sub_nonpos.mpr (pow_le_pow_left₀ (sq_nonneg _) ht _))
    exact mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (pow_le_pow_left₀ (sq_nonneg _) ht _))
  have he (x : ℝ) : x^N = x^(N-1)*x := by rw [← pow_succ,Nat.sub_add_cancel h]
  rw [he a,he b] at hs ⊢
  linarith only [hs]

theorem scalar_mono (a b : ℝ) (hn : Even (side n)) (h₁ : allowed n q) (h₂ : allowed n r)
    (hq : q ∈ Set.Ioo 0 Real.pi) (hr : r ∈ Set.Ioo 0 Real.pi) (h : q ≤ r) :
    ∑ i ∈ Ico 1 (side n), cs r i * kernel a b (side n) i ≤
    ∑ i ∈ Ico 1 (side n), cs q i * kernel a b (side n) i := by
  have hn' : 4 ≤ side n := by unfold side; omega
  rcases (add_nonneg (sq_nonneg a) (sq_nonneg b)).eq_or_lt with hz|hz
  · have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    subst a b
    exact sum_le_sum fun i hi => by rw [zero_k hn' (mem_Ico.mp hi).1 (mem_Ico.mp hi).2,mul_zero,mul_zero]
  have hp := (mul_pos (margin_pos hq) hz).trans_le (den_le a b q)
  have hp' := (mul_pos (margin_pos hr) hz).trans_le (den_le a b r)
  have hc : Real.cos r ≤ Real.cos q := Real.cos_le_cos_of_nonneg_of_le_pi hq.1.le hr.2.le h
  apply le_of_mul_le_mul_left _ hp'
  apply le_of_mul_le_mul_left _ hp
  rw [full_sum a b h₂,mul_left_comm (den a b q) (den a b r),full_sum a b h₁]
  unfold den
  linarith only [mul_nonneg (sub_nonneg.mpr hc) (cross_num a b hn (by omega))]

end Wave

end Clock
end Half
