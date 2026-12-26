module

public import Half.SeamTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! A constant horizontal source on the central stripe with its uniform-word amplitude and angular pressure budget. -/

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


def thrust (ρ : ℝ) (m : ℕ) := ρ / (10^171*m)
def ampX (ρ : ℝ) (m : ℕ) := Real.sqrt (ρ / (10^185*m))

theorem thrust_pos (h : 0 < ρ) (m : ℕ) [NeZero m] : 0 < thrust ρ m := by
  have hm := NeZero.pos m; unfold thrust; positivity

theorem thrust_le (h : 0 ≤ ρ) : thrust ρ m ≤ ρ / m := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  apply div_le_div_of_nonneg_left h hm
  linarith

theorem ampX_pos (h : 0 < ρ) (m : ℕ) [NeZero m] : 0 < ampX ρ m := by
  have hm := NeZero.pos m; unfold ampX; positivity

omit [NeZero m] in
theorem ampX_sq (h : 0 ≤ ρ) : ampX ρ m ^ 2 = ρ / (10^185*m) := by
  unfold ampX; rw [Real.sq_sqrt (by positivity)]

theorem ampX_le (he : ρ ≤ m) : ampX ρ m ≤ 1/10^6 := by
  have hm := NeZero.pos m
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem stripe_budget (h : 0 < ρ) (hl : l ≤ m) (he : |q| = thrust ρ m) :
    power ((4 / ampX ρ m) • (stripe (2*q) : ZMod l → ℝ)) ≤ ρ/10^155 := by
  rw [power_smul]
  have hv := ampX_pos h m
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  refine le_trans (mul_le_mul_of_nonneg_left ((stripe_power (l:=l) (2*q)).trans
    (mul_le_mul_of_nonneg_right (show (l:ℝ) ≤ m by exact_mod_cast hl) (sq_nonneg _)))
      (sq_nonneg _)) ?_
  rw [div_pow,ampX_sq h.le,mul_pow,← sq_abs q,he,thrust]
  field_simp
  norm_num


end Vortex

end Sheet
end Half
