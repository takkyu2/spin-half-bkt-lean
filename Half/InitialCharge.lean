module

public import Half.PhotoCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! A nonzero initial charge forces a large squared gradient or a dim start site. -/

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


open Modes (dir)

def stress (b : Bool) (z : Photo a K m l) (i : Sites m l) :=
  gap (fieldAt z i) (fieldAt z (i+dir b)) + Mass.bit (dimSite z i)

def patch (z : Photo a K m l) (i : Sites m l) :=
  stress false z i + stress true z (i+dir false) +
  stress false z (i+dir true) + stress true z i

theorem approx_l1 (u v : Phase.V) : |Phase.approx u v| ≤ 1/2 + 10^12 * gap u v := by
  have he (b : Bool) : |(u b - v b)*slope b u| ≤ 1/4 + 10^12 * (u b-v b)^2 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (slope_abs ..) (abs_nonneg _)).trans ?_
    nlinarith [sq_nonneg (10^6 * |u b-v b| - 1/20),sq_abs (u b-v b)]
  rw [Phase.approx,gap,Fintype.sum_bool,Fintype.sum_bool]
  exact (abs_add_le ..).trans (by linarith [he true,he false])

variable (z : Photo a K m l) (i : Sites m l)

theorem angle_stress (b : Bool) :
    |angleAt b z i| ≤ 1/2 + 10^21 * stress b z i := by
  let x := atTile z i
  let y := atTile z (i+dir b)
  have h : |angleAt b z i - Phase.approx (fieldAt z i) (fieldAt z (i+dir b))| ≤
      10^8 * stress b z i := by
    rw [angle_step]
    exact angle_error _ _ x.2.1.1 y.2.1.1 (tie b (read x) (read y))
      (unit_value x.1) (unit_value y.1)
  have he := approx_l1 (fieldAt z i) (fieldAt z (i+dir b))
  unfold stress at *
  have hu := gap_nn (fieldAt z i) (fieldAt z (i+dir b))
  have hv := Mass.bit_nn (dimSite z i)
  rw [abs_le] at h he ⊢
  constructor <;> linarith

theorem patch_lb (hu : survivor n z i ≠ 0) : 1 ≤ 10^21 * patch z i := by
  have he := residue_support z i (Nat.zero_le n) hu
  have ht : 1 ≤ |(survivor 0 z i:ℝ)| := by
    exact_mod_cast (show 1 ≤ |survivor 0 z i| by
      by_contra! hh
      rw [abs_lt] at hh
      omega)
  have hc := tally_curl z i 0
  simp only [tally_sum,range_zero,sum_empty,mul_zero,sub_zero] at hc
  have h₁ := abs_le.mp (angle_stress z i false)
  have h₂ := abs_le.mp (angle_stress z (i+dir false) true)
  have h₃ := abs_le.mp (angle_stress z (i+dir true) false)
  have h₄ := abs_le.mp (angle_stress z i true)
  unfold patch
  rcases le_abs.mp ht with h|h <;> linarith


end Vortex

end Sheet
end Half
