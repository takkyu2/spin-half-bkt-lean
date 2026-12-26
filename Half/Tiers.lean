module

public import Half.TotalActivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Numerical scales for the joint-rarity induction and the auxiliary rectangles. -/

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


abbrev tier (k : ℕ) := 2^(k+20)
abbrev gapSize (k : ℕ) := tier k ^ 8
abbrev mesh (k : ℕ) := tier k ^ 10
abbrev scale (a k : ℕ) := a*tier k
abbrev anchor (a k : ℕ) := scale a k ^ 900

def rate (ρ : ℝ) (k : ℕ) := ρ/10^100 + 10^30*k
def shape (ρ : ℝ) (m l : ℕ) := 1000*ρ*((m:ℝ)/l + (l:ℝ)/m)

def Sparse (hr : Ready ρ a) (K k : ℕ) :=
  ∀ {m l : ℕ} [NeZero m] [NeZero l], Dyad m → Dyad l → gapSize k ≤ m → gapSize k ≤ l →
    Rare (prob hr m l (Label K)) (active k) (gapSize k) (shape ρ m l) (rate ρ k)

theorem tier_large (k : ℕ) : 10^6 ≤ tier k := by
  exact le_trans (by norm_num) (Nat.pow_le_pow_right (by decide) (show 20 ≤ k+20 by omega))

theorem tier_large' (k : ℕ) : 10^6 ≤ (tier k:ℝ) := by exact_mod_cast tier_large k

theorem tier_pos (k : ℕ) : 1 < tier k := lt_of_lt_of_le (by norm_num) (tier_large k)

theorem tier_one (k : ℕ) : 1 < (tier k:ℝ) := by exact_mod_cast tier_pos k

theorem gap_mesh (k : ℕ) : gapSize k < mesh k := pow_lt_pow_right₀ (tier_pos k) (by decide)

theorem cover_scale (a k : ℕ) [NeZero a] : tier k ≤ scale a k :=
  Nat.le_mul_of_pos_left _ (NeZero.pos a)

theorem scale_le (a k : ℕ) [NeZero a] : (tier k:ℝ) ≤ scale a k := by
  exact_mod_cast cover_scale a k

theorem scale_one (a k : ℕ) [NeZero a] : 1 < (scale a k:ℝ) := (tier_one k).trans_le (scale_le a k)

theorem scale_pos (a k : ℕ) [NeZero a] : 0 < (scale a k:ℝ) := zero_lt_one.trans (scale_one _ _)

theorem span_le (k : ℕ) : 2*span k ≤ tier k ^ 5 := by
  rw [tier,← pow_mul,span,halfSpan,← pow_succ',← pow_succ']
  gcongr; omega

theorem mesh_anchor (a k : ℕ) [NeZero a] : mesh k ≤ anchor a k :=
  (Nat.pow_le_pow_left (cover_scale a k) 10).trans
    (Nat.pow_le_pow_right ((tier_pos k).le.trans (cover_scale _ _)) (by decide))

theorem span_anchor (a k : ℕ) [NeZero a] : span k ≤ anchor a k :=
  (show span k ≤ 2*span k by omega).trans ((span_le k).trans
    ((Nat.pow_le_pow_right (tier_pos k).le (by decide : 5 ≤ 10)).trans (mesh_anchor _ _)))

theorem span_dyad (k : ℕ) : Dyad (span k) := Dyad.two.mul (.power _)
theorem gap_dyad (k : ℕ) : Dyad (gapSize k) := (Dyad.power _).pow _
theorem mesh_dyad (k : ℕ) : Dyad (mesh k) := (Dyad.power _).pow _
omit [NeZero a] in
theorem anchor_dyad (ha : Dyad a) (k : ℕ) : Dyad (anchor a k) :=
  (ha.mul (.power _)).pow _

theorem shape_symm (ρ : ℝ) (m l : ℕ) : shape ρ m l = shape ρ l m := by rw [shape,shape,add_comm]

theorem shape_nn (h : 0 ≤ ρ) (m l : ℕ) : 0 ≤ shape ρ m l := by unfold shape; positivity

omit [NeZero m] in
theorem shape_price (h : 0 ≤ ρ) (hm : l ≤ m) :
    shape ρ m l ≤ 2000*ρ*m/l := by
  have hl : 0 < (l:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hm' : (l:ℝ) ≤ m := by exact_mod_cast hm
  have hv : 0 < (m:ℝ) := hl.trans_le hm'
  have hh : (l:ℝ)/m ≤ (m:ℝ)/l := by gcongr
  rw [shape,mul_div_assoc (2000*ρ)]
  linarith [mul_le_mul_of_nonneg_left hh h]


end Vortex

end Sheet
end Half
