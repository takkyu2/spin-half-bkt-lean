module

public import Half.BoxStatic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Averaging the tests and checking the numerical slack. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY hiding step

namespace Polar

open Matrix NormedSpace
open scoped Matrix

variable {X Y E I : Type} [Fintype X] [DecidableEq X] [Fintype Y]
  [Fintype E] [Fintype I] [DecidableEq I] {n p : ℕ} {b r : ℝ}

variable {U : Type} [Fintype U]

open Modes

variable [NeZero n] {T : Mesh X} {j : G n ↪ X} {ρ : M X} {K : ℕ}

variable {J : U → G n ↪ X} {D d : ℝ}


theorem push_sum {Y : Type} [Fintype Y] (f : Y → Bool → U → ℝ) :
    ∑ y, ∑ b, ∑ u, f y b u = ∑ u, ∑ y, ∑ b, f y b u := by
  conv_lhs => arg 2; ext y; rw [sum_comm]
  rw [sum_comm]

theorem Pack.upper (h : Pack T J K r d D) (hd : Available (exchange (links T)) r D ρ) :
    ∑ u, gainMode K T (J u) ρ ≤ I₀ n K / 8 * C T J ρ + I₂ n K / 8 * Z T J ρ +
      Fintype.card U * ((n:ℝ)^2 * ((I₀ n K + I₂ n K) / 4)) +
      (n:ℝ)^2 * Fintype.card U / 5000 := by
  have hs := sum_le_sum (s := univ) fun k _ => sum_le_sum (s := univ) fun t _ =>
    weak h.regular h.gauss hd h.fee h.scale.fine (mode_tests h.disjoint T K k t)
  have he (u : U) := (h.patch u).sum_charge h.scale.even ρ K
  simp only [sum_add_distrib] at hs
  rw [push_sum,push_sum,push_sum] at hs
  simp only [he,total_cost h.scale.even,sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,
    Modes.card,Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hs
  unfold gainMode C Z
  linarith only [hs]

theorem Pack.lower (h : Pack T J K r d D) (hd : Density ρ) :
    (n:ℝ)^2 * (Fintype.card U * (n:ℝ)^2/2 + C T J (turnState ρ)/4) -
      (∑ u, kept K (J u) ρ) - Fintype.card U * (n:ℝ)^4/2000 ≤ ∑ u, gainMode K T (J u) ρ := by
  have hs := sum_le_sum (s := univ) fun u _ => h.scale.gain (h.patch u) hd
  simp only [sum_sub_distrib,← Finset.mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← Finset.sum_div] at hs
  unfold C
  linarith only [hs]

theorem margin {N m p q x y z a b : ℝ} (hN : 1 ≤ N) (hm : 0 ≤ m)
    (hp : -m/5000 ≤ p) (hz : z ≤ p + m/5000)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a + b ≤ 39/20*N)
    (h : N*(m*N/2 + q/4) - x - m*N^2/2000 ≤ y)
    (k : y ≤ a/8*p + b/8*z + m*(N*((a+b)/4)) + N*m/5000) :
    m*N^2/100 + (q-p)*N/4 ≤ x := by
  have hn : 0 ≤ N := by linarith
  have he : 0 ≤ p + 2*m*N := by nlinarith
  have ht := mul_le_mul_of_nonneg_right hc he
  have hh := mul_le_mul_of_nonneg_left hz hb
  have hi := mul_le_mul_of_nonneg_right (show b ≤ 2*N by linarith) hm
  have hx := mul_le_mul_of_nonneg_left hp hn
  have hu := mul_le_mul_of_nonneg_left (show N ≤ N^2 by nlinarith) hm
  linarith only [ht,hh,hi,hx,hu,h,k,mul_nonneg hm (sq_nonneg N)]

end Polar
end Half
