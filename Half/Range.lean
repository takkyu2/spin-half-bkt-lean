module

public import Half.FourierTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Finite-volume oscillatory error and a sequence of allowed wavevectors approaching each real frequency. -/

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


theorem tail_estimate (hc : 0 ≤ c) (hl : 0 < l) (hn : 2*(2*l+1) ≤ side n)
    (hq : q ∈ Set.Ioo 0 Real.pi) (ha : allowed n q) :
    margin q * dist (transverse c n q) (ends (part c n n q) (2*l+1)) ≤
      4*charge c / (↑(l+1:ℕ):ℝ) := by
  have he (i) (hi : 0 < i) (hj : i < side n) :
      part c n n q (side n-i) = part c n n q i := by
    rw [part,part,cs_mirror ha hj.le,mirror hc hi hj]
  rw [Real.dist_eq,← square,pol_range hc ha,
    trim_sum (by omega : 1 ≤ 2*l+1) hn he,add_sub_cancel_left]
  let s := Ico (2*l+1) (side n+1-(2*l+1))
  have hs : s ⊆ Ico 1 (side n) := by intro i hi; simp only [s,mem_Ico] at hi ⊢; omega
  have ht := (poly_limit hc hs n q).abs.const_mul (margin q)
  have hz : margin q * |-(∑ i ∈ s, part c n n q i) * freeZ 0 c n n| ≤
      (side n:ℝ) * (4*(expense c n l * bulk c n ^ side n)) := by
    apply le_of_tendsto ht
    filter_upwards [clock_tail hc hl hn hq] with k hk
    rw [abs_mul,abs_of_pos (side_pos _),mul_left_comm]
    exact mul_le_mul_of_nonneg_left hk (side_pos n).le
  rw [abs_mul,abs_neg,abs_of_pos (freeZ_pos ..),← mul_assoc] at hz
  apply le_of_mul_le_mul_right _ (freeZ_pos 0 c n n)
  refine hz.trans ?_
  have hp := side_pos n
  have hh := charge_pos hc
  rw [expense,show (side n:ℝ) * (4 * (charge c / (↑(l+1:ℕ)*(side n:ℝ)) *
    bulk c n ^ side n)) = 4*charge c / (↑(l+1:ℕ):ℝ) * bulk c n ^ side n by field_simp]
  exact mul_le_mul_of_nonneg_left (Cylinder.floor hc n n) (by positivity)

def pick (q : ℝ) (n : ℕ) := (⌊q / first n⌋ : ℝ) * first n

theorem pick_allowed (q : ℝ) (n : ℕ) : allowed n (pick q n) := by
  refine ⟨⌊q / first n⌋,?_⟩
  rw [pick,mul_assoc,first,div_mul_cancel₀ _ (side_pos _).ne']

theorem pick_limit (q : ℝ) : Tendsto (pick q) atTop (𝓝 q) := by
  have ht : Tendsto first atTop (𝓝 0) := side_top.const_div_atTop _
  have hu := tendsto_const_nhds (x:=q) (f:=atTop (α:=ℕ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun i => q-first i) (by
    simpa using hu.sub ht) hu (fun n => ?_) (fun n => ?_)
  · have h := (div_lt_iff₀ (first_pos n)).mp (Int.lt_floor_add_one (q / first n))
    unfold pick; linarith only [h]
  exact (le_div_iff₀ (first_pos n)).mp (Int.floor_le (q / first n))

theorem margin_limit {f : ℕ → ℝ} (ht : Tendsto f atTop (𝓝 q)) :
    Tendsto (fun i => margin (f i)) atTop (𝓝 (margin q)) :=
  ((Real.continuous_cos.continuousAt.tendsto.comp ht).abs).const_sub 1

end Wave

end Clock
end Half
