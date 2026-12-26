module

public import Half.Circulation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Dimensions for the terminal scale, allowing a thin horizontal remainder and an arbitrary larger physical height. -/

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


structure Stage (ρ : ℝ) (a n m l p : ℕ) : Prop where
  dl : Dyad l
  room : 8 * anchor a n ≤ l
  slim : l ≤ m
  aspect : m ≤ 16*l
  remote : 2*(a*l) ≤ side p
  short : side p ≤ 2*(a*m)
  split : 16 * gapSize n ∣ m
  late : ρ ≤ n
  volume : (m:ℝ)*l ≤ Real.exp (10^6*n)

namespace Stage

variable (H : Stage ρ a n m l p)
include H

omit [NeZero a] [NeZero m] [NeZero l] in
theorem fits : a*l ≤ side p := by have := H.remote; omega

omit [NeZero a] [NeZero m] [NeZero l] in
theorem abundant : anchor a n ≤ l/4 := by have := H.room; omega

omit [NeZero m] [NeZero l] in
theorem enough : widthAt n ≤ l/4 := by
  have ht := (gap_mesh n).trans_le (mesh_anchor a n)
  have := H.room
  unfold widthAt
  omega

omit [NeZero m] [NeZero l] in
theorem interior : reach n+1 ≤ l/4 := by have := H.enough; have := width_reach n; omega

omit [NeZero m] [NeZero l] in
theorem many : 16 ≤ l := by
  have := H.enough
  have ht := gap_room n
  have hp : 0 < (2:ℕ)^n := by positivity
  unfold widthAt at *
  omega

omit [NeZero m] [NeZero l] in
theorem block : a ≤ l/4 :=
  (Nat.le_mul_of_pos_right a (by positivity)).trans ((first_le a n).trans H.abundant)

omit [NeZero m] [NeZero l] in
theorem layer (h : k ≤ n) : span k ≤ l/4 :=
  (span_anchor a k).trans ((anchor_mono a h).trans H.abundant)

omit [NeZero a] [NeZero m] [NeZero l] in
theorem leakage (hρ : 0 ≤ ρ) (ha : 0 < a) (hm : 0 < m) : leak ρ p a m ≤ 64*ρ := by
  rw [leak,div_le_iff₀ (by positivity)]
  have he : (side p:ℝ) ≤ 2*↑(a*m:ℕ) := by exact_mod_cast H.short
  linarith only [mul_le_mul_of_nonneg_left he hρ]

omit [NeZero a] [NeZero m] [NeZero l] in
theorem wide : (scale a n:ℝ)^900 ≤ m := by
  have := H.room; have := H.slim
  exact_mod_cast (show anchor a n ≤ m by omega)

end Stage


end Vortex

end Sheet
end Half
