module

public import Half.Standby
public import Half.LaunchFee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Small quadratic transfer costs at every height above the polynomial anchor. -/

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


theorem Sparse.short (hs : Sparse hr K k) (hc : cold ρ a) (b : Bool) :
    (lens a K k b).Short hr (span k) (anchor a k * 2) (2*cap k) (bill a k/2) := by
  intro u hu
  have hp := cap_pos k
  have hh := ceiling_pos k
  have hy := allowance_pos a k
  have hw : span k ≤ anchor a k * 2 := by have := span_anchor a k; omega
  have he : 1 ≤ ceiling k * (2*cap k)^2 := (ceiling_cap k).trans (by gcongr; linarith)
  refine Form.Kit.costs.mono ((lens a K k b).smooth hr _ hw (d:=0) le_rfl (by positivity) hh he
    hh.le hy.le (allowance_small a k) hu ?_) (mul_le_mul_of_nonneg_right ?_ (power_nn u))
  · intro s hs'
    rw [zero_mul,add_zero]
    exact hs.standby hc b rfl _ hs'
  linarith [allocation a k,mul_pos hy hh]

theorem Sparse.long (hs : Sparse hr K k) (hc : cold ρ a) (b : Bool) :
    (lens a K k b).Long hr (span k) (anchor a k) (cap k) (2*bill a k) := by
  apply (lens a K k b).launch hr le_rfl (le_trans (by norm_num) (Box.cold_huge hc))
    (anchor_dyad (Dyad.sized hc.2) k) (cap_pos _).le (ceiling_pos _) (ceiling_cap _)
    (bill_le _ _) (allowance_pos _ _).le (allowance_small _ _) (allocation _ _) (setup hc _)
    (hs.short hc b)

theorem lid_value (k : ℕ) :
    (span k:ℝ) * ((↑(span k*2:ℕ):ℝ) * (1/(tier k:ℝ)^60))^2 ≤ cap k ^ 2 := by
  have hp := tier_one k
  have hn : 0 < (tier k:ℝ) := by positivity
  have hs : (↑(span k*2:ℕ):ℝ) ≤ (tier k:ℝ)^5 := by
    exact_mod_cast (mul_comm _ _).le.trans (span_le k)
  refine le_trans (mul_le_mul (span_real k)
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hs
      (by positivity : 0 ≤ 1/(tier k:ℝ)^60)) 2) (by positivity) (by positivity)) ?_
  unfold cap
  generalize (tier k:ℝ) = x at hp hn ⊢
  field_simp
  exact one_le_pow₀ hp.le

omit [NeZero l] in
theorem lid_le {u : ZMod l → ℝ} (hu : Capped u (1/(tier k:ℝ)^60)) :
    Sensor.Lid (span k) ((↑(span k*2:ℕ):ℝ) • u) (cap k) := by
  apply Sensor.Lid.of_cap _ (cap_pos k).le (lid_value _)
  intro i
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hu i) (by positivity)

theorem total_fee (a k : ℕ) [NeZero a] :
    (↑(span k*2:ℕ):ℝ) * (2*bill a k) ≤ 1/(scale a k:ℝ)^90 := by
  have hx := (tier_large' _).trans (scale_le a k)
  have hv := scale_pos a k
  have hw := (span_real k).trans (pow_le_pow_left₀ (by positivity) (scale_le a k) 5)
  rw [Nat.cast_mul,Nat.cast_ofNat,bill]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw (show (0:ℝ) ≤ 2 by norm_num))
    (by positivity)).trans ?_
  generalize (scale a k:ℝ) = x at hx hv ⊢
  field_simp
  linarith [lower_power hx (by decide : 1 ≤ 5)]


end Vortex

end Sheet
end Half
