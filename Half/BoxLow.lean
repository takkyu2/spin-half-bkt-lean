module

public import Half.BoxSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The positive low-frequency weight for a family of disjoint patches. -/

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


theorem Pack.one_axis (h : Pack T J K r d D) (hd : Available (exchange (links T)) r D ρ) :
    Fintype.card U * ((n:ℝ)^2)^2/100 + (C T J (turnState ρ)-C T J ρ)*n^2/4 ≤
      ∑ u, kept K (J u) ρ := by
  obtain ⟨hp,hz⟩ := h.corr hd
  have hN : (1:ℝ) ≤ (n:ℝ)^2 := one_le_pow₀ (by exact_mod_cast (NeZero.one_le : 1 ≤ n))
  refine margin hN (Nat.cast_nonneg _) hp hz (I₀_nn n K) (I₂_nn ..) (spin_wave h.scale.small)
    ?_ (h.upper hd)
  rw [← pow_mul]
  exact h.lower hd.toDensity

theorem Pack.low (h : Pack T J K r d D) (hd : Available (exchange (links T)) r D ρ) :
    Fintype.card U * (n:ℝ)^4/50 ≤
      ∑ u, (kept K (J u) ρ + kept K (J u) (turnState ρ)) := by
  have ht := h.one_axis hd.turnState
  rw [turn_twice] at ht
  rw [sum_add_distrib]
  linarith only [h.one_axis hd,ht]

def Projects (n K : ℕ) [NeZero n] (w : (G n → ℝ) → G n → ℝ) :=
  ∀ v : G n → ℝ, (∀ y, |v y| ≤ 1) → ∃ u : Bool → G n → ℝ,
    (∀ k t, coef k t v = coef k t (w v) + divCoef k t u) ∧
    norm2 u ≤ K * (n:ℝ)^2/16000

def massSq (w : (G n → ℝ) → G n → ℝ) (j : G n ↪ X) (ρ : M X) :=
  avg ρ (fun i => ∑ y, w (spins j i) y ^ 2)

variable {w : (G n → ℝ) → G n → ℝ}

theorem Projects.upper (h : Projects n K w) (hk : 0 < K) (hd : Density ρ) (j : G n ↪ X) :
    kept K j ρ ≤ 2 * (n:ℝ)^2 * massSq w j ρ + (n:ℝ)^4/1000 := by
  unfold kept massSq
  rw [← avg_mul,← hd.const ((n:ℝ)^4/1000),← avg_add]
  apply hd.le
  intro i
  obtain ⟨u,he,hu⟩ := h (spins j i) (fun y => (val_abs ..).le)
  refine (projection hk he).trans (add_le_add_right ?_ _)
  rw [div_le_iff₀ (by positivity : 0 < (K:ℝ))]
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (n:ℝ))]

theorem Pack.mass (h : Pack T J K r d D) (hd : Available (exchange (links T)) r D ρ)
    (hw : Projects n K w) :
    Fintype.card U * (n:ℝ)^2/125 ≤
      ∑ u, (massSq w (J u) ρ + massSq w (J u) (turnState ρ)) := by
  have he := (h.low hd).trans (sum_le_sum fun u _ =>
    add_le_add (hw.upper h.scale.pos hd.toDensity (J u))
      (hw.upper h.scale.pos hd.turnState.toDensity (J u)))
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum] at he
  have hn := NeZero.pos n
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (n:ℝ)^2)).mp
  rw [sum_add_distrib]
  linarith only [he,show 0 ≤ (Fintype.card U:ℝ)*n^4 by positivity]

end Polar
end Half
