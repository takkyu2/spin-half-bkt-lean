module

public import Half.Payout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A uniform bound for separated bands after summation over the full transverse direction. -/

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

namespace Cut

variable {l m b g d h i j : ℕ}


variable {a : ℕ}

def fee (c : ℝ) := 2*c + (c+1)*192*Real.exp c

def budget (c : ℝ) := 4*rate c+1+fee c

def pair (h : ℕ) (w : Web n p k) (y : Coord p) :=
  sample 0 h w y * sample (2*h+2*h) h w y

def play (c : ℝ) (a : ℕ) (w : Web n p k) (y : Coord p) :=
  wager c (a^2) (a^3) (sample 0 (a^2) w y) (sample (2*a^2+2*a^2) (a^2) w y)

theorem budget_pos (hc : 0 ≤ c) : 0 < budget c := by unfold budget rate fee; positivity

theorem price_play (hc : 0 ≤ c) (ha : 0 < a) (hn : 8*a^2 ≤ side n) (y : Coord p) :
    ∀ᶠ k in atTop, avg c n p k (fun w => pair (a^2) w y) ≤
      (a:ℝ)^3 * avg c n p k (fun w => play c a w y) + fee c*a := by
  filter_upwards [sample_fourth hc ha (show 0+2*a^2 ≤ side n by omega) y,
    sample_fourth hc ha (show 2*a^2+2*a^2+2*a^2 ≤ side n by omega) y,
    (avg_one c n p).eventually_lt_const (by norm_num : (1:ℝ)<2)] with k hu hv hw
  have hh := mono (k := k) (n := n) (p := p) hc
    (F := fun w => pair (a^2) w y)
    (G := fun w => (a:ℝ)^3 * play c a w y + c*a*1 + ((c+1)/(a:ℝ)^3) *
      (sample 0 (a^2) w y ^ 4 + sample (2*a^2+2*a^2) (a^2) w y ^ 4))
    fun w => by rw [mul_one]; exact recover hc ha _ _
  rw [avg_add,avg_add,avg_mul,avg_mul,avg_mul,avg_add] at hh
  refine hh.trans ?_
  have hx := mul_le_mul_of_nonneg_left (add_le_add hu hv) (show 0 ≤ (c+1)/(a:ℝ)^3 by positivity)
  have he : (c+1)/(a:ℝ)^3 * (96 * Real.exp c * (a:ℝ)^4 + 96 * Real.exp c * (a:ℝ)^4) =
      (c+1)*192*Real.exp c*a := by field_simp; ring
  rw [he] at hx
  unfold fee
  linarith only [hx,mul_le_mul_of_nonneg_left hw.le (show 0 ≤ c*a by positivity)]

theorem separated_bands (hc : 0 ≤ c) (ha : 0 < a) (hn : 8*a^2 ≤ side n) (hp : a^2 ≤ side p) :
    ∀ᶠ k in atTop, avg c n p k (fun w => ∑ y, pair (a^2) w y) ≤ budget c * a * side p := by
  filter_upwards [eventually_all.mpr (price_play (p:=p) hc ha hn),
    jensen hc (by positivity : 0 < a^2) (by positivity : 0 < a^3) hn hp] with k hk hj
  have he := sum_le_sum (s := univ) (fun y _ => hk y)
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,show Fintype.card (Coord p) = side p by simp [Coord],nsmul_eq_mul] at he
  rw [avg_sum]
  apply he.trans
  have h : ∑ y, avg c n p k (fun w => play c a w y) ≤ (4 * rate c + 1) * side p / (↑(a^2:ℕ):ℝ) := by
    unfold exposure at hj
    simpa only [avg_sum,play] using hj
  refine (add_le_add (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (a:ℝ)^3)) le_rfl).trans_eq ?_
  unfold budget
  push_cast
  field_simp

end Cut


end Clock
end Half
