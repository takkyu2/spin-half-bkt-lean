module

public import Half.Embed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Clustering on a strip of short side at least twice the separating radius. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Mix

open Matrix NormedSpace

variable {X E D I : Type} [Fintype X] [DecidableEq X] [Fintype E] [Fintype D] [DecidableEq D]
  [Fintype I] {c : ℝ} {n p : ℕ}


variable {a k : ℕ}

def inside (k a : ℕ) (φ : Edge n p → ℝ) : Prop :=
  ∀ e, φ e ≠ 0 → ∀ b, R (place p (gridNet n p e b) - hub p k) ≤ a

def beyond (k : ℕ) (φ : Edge n p → ℝ) : Prop :=
  ∀ e, φ e ≠ 0 → ∀ b, k ≤ R (place p (gridNet n p e b) - hub p k)

theorem rectangle (hc : 0 ≤ c) (hk : a < k) (hn : 2*k ≤ side n) (hp : side n ≤ side p)
    {φ ψ : Edge n p → ℝ} (hφ : inside k a φ) (hψ : beyond k ψ) (hsize : toll φ + toll ψ ≤ 16) :
    |ch c (gridNet n p) (φ+ψ) - ch c (gridNet n p) φ * ch c (gridNet n p) ψ| ≤
    fee c a * (k:ℝ) ^ (-exponent 0 1 c) := by
  let u := 4 * exponent 0 1 c
  have he := exponent_pos zero_le_one hc 0
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 := by unfold u exponent; field_simp; nlinarith [mul_nonneg hc (sq_nonneg (cap 0))]
  have ht : 0 < u * harmonicSum k - u * harmonicSum a :=
    sub_pos.mpr (mul_lt_mul_of_pos_left (harmonic_strict hk) hu)
  have h₁ : reaches (gridNet n p) φ (mesa n p a k u) (u*harmonicSum k-u*harmonicSum a) := by
    intro e h b
    rw [mesa,Function.comp_apply,plateau,shellField,max_eq_left]
    exact mul_le_mul_of_nonneg_left (harmonic_strict.monotone ((min_le_right ..).trans
      (hφ e h b))) hu.le
  have h₂ : reaches (gridNet n p) ψ (mesa n p a k u) 0 := by
    intro e h b
    rw [mesa,Function.comp_apply,plateau,shellField,min_eq_left (hψ e h b),max_eq_right (sub_pos.mp ht).le,sub_self]
  obtain ⟨hf,hE⟩ := mesa_bounds hk hu.le hu' hn hp
  refine (cluster hc (grid_noloop _ _) ht h₁ h₂ hf).trans ?_
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [fee,Real.rpow_def_of_pos hk',mul_assoc 4 (Real.exp _),← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hd : 8 * c * u ≤ 1 / 2 := by
    simpa only [show cap 0 = 1 by norm_num [cap,spin],one_pow,mul_one] using
      exponent_cost zero_le_one hc 0
  have h₃ := mul_le_mul_of_nonneg_right hd (mul_nonneg hu.le (harmonic_nonneg k))
  have h₄ := mul_le_mul_of_nonneg_right
    ((Real.log_le_log hk' (show (k:ℝ) ≤ 1+k by linarith)).trans (harmonic_log k)) he.le
  have h₅ := mul_le_mul_of_nonneg_left (add_le_add hsize hE) hc
  unfold u at *
  linarith only [h₃,h₄,h₅]



end Mix
end Half
