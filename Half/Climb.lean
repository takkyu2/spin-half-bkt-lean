module

public import Half.Inflation
public import Half.Cap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Vertical induction with a summable allowance and a uniform sup norm cap. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet

open Matrix NormedSpace Polar
open scoped Matrix

variable {n p k a m l : ℕ} {r : ℝ}

open Clock (Ribbon TM Web price bill hRoll vRoll)

open Modes hiding R

variable [NeZero a] [NeZero m] [NeZero l]

set_option synthInstance.maxSize 512

variable {U : Type} [Fintype U] [Nonempty U] {w q j : ℕ} [NeZero w] [NeZero q] [NeZero j]

open Form Cylinder

variable (hr : Ready r a) (g : a*l ≤ side p) {c d t : ℝ}

namespace Sensor

variable (A : Sensor a w U)


variable {W : ℕ} [NeZero W]
variable {D H b y : ℝ}

theorem enlarge (hG : w ≤ W) (hr₁ : 1 ≤ r) (h : l = q*4)
    (hb : 0 ≤ b) (hH : 0 < H) (hb' : 1 ≤ H*b^2) (hD : D ≤ H)
    (hy : 0 ≤ y) (hy' : y ≤ 1/10^6) (h₁ : 0 ≤ pay D H y)
    (hf : 8*(r*w+W)/q ≤ y^3) (hc : A.Short hr W (q*2) (room b y) (pay D H y)) :
    A.Short hr W l (room b (y*(9/10))) (pay D H (y*(9/10))) := by
  obtain ⟨hL,hw⟩ := fee_survive (r:=1) (w:=W) (q:=q) le_rfl hy hy' (by
    apply le_trans _ hf
    have : 0 ≤ r := by linarith
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg this (Nat.cast_nonneg (α:=ℝ) w)]) (by positivity))
  have he := pay_step hy hy' hL hD h₁ hH.le
  have h₀ := survives hy' hL
  have hd : pay D H y / (lambda q W)^2 ≤ H :=
    (le_add_of_nonneg_right (by positivity)).trans (he.trans (pay_le hD (by positivity) hH.le))
  intro v hv
  have hm : Lid W v (lambda q W * room b y) := fun i =>
    (hv i).trans (room_step hy hy' hL hb)
  have ht : b ≤ lambda q W * room b y := by
    refine le_trans ?_ (room_step hy hy' hL hb)
    unfold room; nlinarith
  refine Kit.costs.mono (A.smooth hr _ (show W ≤ l by omega) (div_nonneg h₁ (sq_nonneg _)) (hb.trans ht) hH
    (hb'.trans (by gcongr)) hd hy hy' hm ?_) (mul_le_mul_of_nonneg_right he (power_nn v))
  intro u hu
  exact (A.envelope hr hG h hw hc h₁ _ hu).mono (by
    have ht : 8*r*w/q ≤ y^3 := le_trans (b:=8*(r*w+W)/q) (div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) W]) (by positivity)) hf
    linarith only [ht])

theorem climb (hG : w ≤ W) (hr₁ : 1 ≤ r) (q : ℕ) [NeZero q]
    (hb : 0 ≤ b) (hH : 0 < H) (hb' : 1 ≤ H*b^2) (hD : D ≤ H)
    (hy : 0 ≤ y) (hy' : y ≤ 1/10^6) (h₁ : 0 ≤ pay D H y)
    (hf : 8*(r*w+W)/q ≤ y^3) (hc : A.Short hr W (q*2) (room b y) (pay D H y)) (n : ℕ) :
    A.Short hr W ((q*2^n)*2) b D := by
  have hh (i : ℕ) : 0 ≤ y*(9/10)^i ∧ y*(9/10)^i ≤ y :=
    ⟨by positivity,mul_le_of_le_one_right hy (pow_le_one₀ (by norm_num) (by norm_num))⟩
  have ht (i : ℕ) : 8*(r*w+W)/(↑(q*2^i:ℕ):ℝ) ≤ (y*(9/10)^i)^3 := by
    push_cast
    rw [div_mul_eq_div_div,mul_pow,div_le_iff₀ (by positivity),mul_assoc (y^3),
      ← pow_mul,mul_comm i, pow_mul,← mul_pow]
    exact hf.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  have hu (i : ℕ) :
      A.Short hr W ((q*2^i)*2) (room b (y*(9/10)^i)) (pay D H (y*(9/10)^i)) := by
    induction i with
    | zero => simpa using hc
    | succ i ih =>
      rw [pow_succ (9/10:ℝ),← mul_assoc y]
      have hp : 0 ≤ pay D H (y*(9/10)^i) := by
        apply le_trans h₁
        exact sub_le_sub_left (by gcongr; exact (hh i).2) _
      apply A.enlarge hr hG hr₁ (show (q*2^(i+1))*2 = (q*2^i)*4 by ring)
        hb hH hb' hD (hh i).1 ((hh i).2.trans hy') hp (ht i) ih
  intro v hv
  have := (hh n).1
  exact (hu n v (fun i => (hv i).trans (by unfold room; nlinarith))).mono
    (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (power_nn _))

end Sensor

end Sheet
end Half
