module

public import Half.Readout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Readout size in any admissible state. No site is measured in both axes. -/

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

variable {a m l : ℕ} [NeZero a] [NeZero m] [NeZero l] [NeZero p]

variable {J : U → G n ↪ X} {D : ℝ}


theorem off_id (m : X → Bool) (j : G n ↪ X) (b : Bool) (i : State X) :
    test (put j (off m j b)) i = component m j b i - magnet j i/2 := by
  rw [test_put,component_eq,← mass_action]
  simp only [off,sub_mul,div_mul_eq_mul_div,sum_sub_distrib,← Finset.sum_div]

theorem off_bound (m : X → Bool) (j : G n ↪ X) (b : Bool) (i : State X) :
    |test (put j (off m j b)) i| ≤ 1/2 := by
  rw [test_put]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul,off_size,spins,val_abs,mul_one,← Finset.sum_div,mass_total,le_refl]

theorem Family.readout (h : Family T J r D) (hd : Available (exchange (links T)) r D ρ)
    {M : X → Bool} (hm : ∀ u, Balanced M (J u)) (b : Bool) :
    ∑ u, magAxis (J u) ρ ≤
      8 * (∑ u, avg ρ (fun i => component M (J u) b i ^2)) +
        160 * spanLoss r n * Fintype.card U := by
  have ht := h.spread (f := fun u => off M (J u) b) hd (by
    intro u y
    rw [off_size,unitMass]
    exact div_le_self (by positivity) (by norm_num)) (fun u => off_zero (hm u) b)
    (fun u => off_bound _ _ _)
  have he (u : U) : magAxis (J u) ρ ≤ 8 * avg ρ (fun i => component M (J u) b i ^2) +
      8 * meanSquare ρ (put (J u) (off M (J u) b)) := by
    unfold magAxis meanSquare
    rw [← avg_mul,← avg_mul,← avg_add]
    refine hd.toDensity.le fun i => ?_
    rw [off_id]
    nlinarith [sq_nonneg (4 * component M (J u) b i - magnet (J u) i)]
  have ha := sum_le_sum (s := univ) fun u _ => he u
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at ha
  linarith only [ha,ht]

set_option exponentiation.threshold 512 in
omit [NeZero n] in
theorem Sized.span (hn : Sized r n) (hr : 0 < r) : spanLoss r n ≤ 1/10^7 := by
  have ht : (10:ℝ)^8 ≤ n := seed_large.trans (Nat.cast_le.mpr ((show seed ≤ width by
    unfold seed width; exact Nat.pow_le_pow_right (by decide) (by decide)).trans hn.ge))
  have hx : (n:ℝ)/r ≤ 1/10^8 := by rw [div_le_iff₀ hr]; linarith [hn.2.1]
  unfold spanLoss
  linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^8) ht]

theorem Family.measured_size (h : Family T J r D) (hd : Available (exchange (links T)) r D ρ)
    (hr : 2^3500 ≤ r) (hn : Sized r n) {M : X → Bool} (hm : ∀ u, Balanced M (J u)) :
    Fintype.card U / 2000 ≤ avg (mask M ρ) (totalSq M J) := by
  have ha := h.amplitude hd hr hn
  unfold orderSq mag at ha
  rw [sum_add_distrib] at ha
  unfold totalSq lengthSq
  rw [avg_sum]
  simp only [Fintype.sum_bool,avg_add,sum_add_distrib]
  simp only [measured M,mask_false]
  have he := h.readout hd hm false
  have ht := h.readout hd.turnState hm true
  unfold turnState at ha ht
  linarith only [he,ht,ha,mul_le_mul_of_nonneg_right (hn.span h.rp)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card U)),Nat.cast_nonneg (α := ℝ) (Fintype.card U)]

end Polar
end Half
