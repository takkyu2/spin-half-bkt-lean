module

public import Half.SeamTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Reserve a factor of the measurement size in every Hölder denominator to make the total boundary cost bounded. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


open Phase
variable {m l a K k n j r s t : ℕ} {x y z : P} {b c : Bool}


variable [NeZero a] [NeZero m] [NeZero l] {w v : ℕ} [NeZero w] [NeZero v]

set_option synthInstance.maxSize 512


set_option exponentiation.threshold 5000

variable {ρ C D B : ℝ} {hr : Ready ρ a}


variable {ι : Type} [Fintype ι] {f : ι → Sites m l} {i u : Sites m l}


open Scene (reach)
variable {p : ℕ} {q : ℝ}


variable {M : ℕ}


theorem scale_sum (a n : ℕ) [NeZero a] :
    ∑ i ∈ range n, 1 / (scale a i:ℝ) ≤ 1/(a:ℝ) := by
  simp only [scale,Nat.cast_mul,one_div,mul_inv,← mul_sum]
  rw [← one_div (a:ℝ)]
  exact mul_le_of_le_one_right (by positivity)
    (by simp only [← one_div]; linarith [tiers_sum n])

theorem scale_large (a k : ℕ) [NeZero a] : 10^6 ≤ (scale a k:ℝ) :=
  (tier_large' k).trans (scale_le a k)

theorem layer_numbers {S T R L X : ℝ} (hp : 4 ≤ S) (ht : 0 < T) (hb : T ≤ S)
    (hX : 0 < X) (hL : L ≤ X) (hR : R ≤ S^2) (hw : S^900 ≤ X) (hq : |q| ≤ R/X) :
    |S * (-4*q)| ≤ 1/T^60 ∧ 1/S^90 * (X*(L*(S*(-4*q))^2)) ≤ 1 := by
  have hs : 1 ≤ S := by linarith
  have h : 0 < S := by linarith
  have h₁ : |S * (-4*q)| ≤ S^4 / X := by
    rw [abs_mul,abs_of_pos h,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<4)]
    calc
      _ ≤ S * (S * (S^2 / X)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hp (hq.trans (div_le_div_of_nonneg_right hR hX.le)) (abs_nonneg _) h.le) h.le
      _ = _ := by ring
  constructor
  · refine h₁.trans ?_
    rw [div_le_div_iff₀ hX (by positivity),one_mul]
    have he : S^4*S^60 ≤ X := by
      rw [← pow_add]
      exact (pow_le_pow_right₀ hs (show 4+60 ≤ 900 by decide)).trans hw
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hb 60) (by positivity)).trans he
  rw [← sq_abs (S * (-4*q))]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul hL
      (pow_le_pow_left₀ (abs_nonneg _) h₁ 2) (sq_nonneg _) hX.le) hX.le)
        (show (0:ℝ) ≤ 1/S^90 by positivity)) ?_
  field_simp
  exact one_le_pow₀ hs

omit [NeZero l] in
theorem layer_budget (hc : cold ρ a) (hw : (scale a k:ℝ)^900 ≤ m) (hl : l ≤ m)
    (hq : |q| ≤ ρ / m) :
    |(scale a k:ℝ) * (-4*q)| ≤ 1/(tier k:ℝ)^60 ∧
    1/(scale a k:ℝ)^90 *
      (m*(l*((scale a k:ℝ) * (-4*q))^2)) ≤ 1 := by
  exact layer_numbers (le_trans (by norm_num) (scale_large a k)) (by positivity) (scale_le a k)
    (Nat.cast_pos.mpr (NeZero.pos m)) (by exact_mod_cast hl) (scale_temp hc k) hw hq


end Vortex

end Sheet
end Half
