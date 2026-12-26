module

public import Half.Antipodes
public import Half.Cylinder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Uniform norms for changing the horizontal circumference at fixed vertical period. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

open Cylinder

variable {l g d i j a b e : ℕ} {R : ℝ}

def reserve (c R : ℝ) := (c+2) * Real.exp (c * (Real.pi/2)^2 * R)

theorem reserve_pos (hc : 0 ≤ c) (R : ℝ) : 0 < reserve c R := by unfold reserve; positivity

theorem charge_le (hc : 0 ≤ c) (hw : (side p:ℝ) ≤ R * side n) :
    freeZ 0 c n p ≤ Real.exp (c * (Real.pi/2)^2 * R) * bulk c p ^ side n := by
  apply (Cylinder.price hc n p).trans
  apply mul_le_mul_of_nonneg_right _ (pow_pos (bulk_pos hc p) _).le
  rw [Real.exp_le_exp,tax,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (side_pos _)).mpr hw) (by positivity)

theorem reserve_Z (hc : 0 ≤ c) (hw : (side p:ℝ) ≤ R * side n) :
    (c+1) * freeZ 0 c n p ≤ reserve c R * bulk c p ^ side n := by
  rw [reserve,mul_assoc (c+2)]
  exact mul_le_mul (by linarith) (charge_le hc hw) (freeZ_pos ..).le (by positivity)

def ren (p k : ℕ) (c : ℝ) (l g d : ℕ) :=
  H p k c l g d / bulk c p ^ (2*l+2*g+2*d)

theorem ren_nn (hc : 0 ≤ c) (p k l g d : ℕ) : 0 ≤ ren p k c l g d :=
  div_nonneg (H_nn ..) (pow_pos (bulk_pos hc p) _).le

theorem ren_mid (hc : 0 ≤ c) (hi : a+d = 2*i) (hj : e+b = 2*j) (p k l : ℕ) :
    ren p k c l i j ^ 2 ≤ ren p k c l a b * ren p k c l d e := by
  rw [ren,ren,ren,div_pow,div_mul_div_comm,← pow_add,← pow_mul,
    show (2*l+2*i+2*j)*2 = 2*l+2*a+2*b+(2*l+2*d+2*e) by omega]
  exact div_le_div_of_nonneg_right (middle (bare_symm ..) (front p k c l) hi hj)
    (pow_pos (bulk_pos hc p) _).le

theorem ren_high (hc : 0 ≤ c) (hR : 0 ≤ R)
    (hl : 2 ≤ l) (hs : (l:ℝ) ≤ side p) (hw : (side p:ℝ) ≤ R * (2*l)) (g d : ℕ) :
    ∀ᶠ k in atTop, ren p k c l g d ≤ reserve c R := by
  let n := 2*l+2*g+2*d-4
  have he : side n = 2*l+2*g+2*d := by unfold n side; omega
  have h : (side p:ℝ) ≤ R * side n := by
    apply hw.trans
    apply mul_le_mul_of_nonneg_left _ hR
    exact_mod_cast (show 2*l ≤ side n by omega)
  filter_upwards [short_upper hc he p hs] with k hk
  rw [ren,← he,div_le_iff₀ (pow_pos (bulk_pos hc _) _)]
  exact hk.trans (reserve_Z hc h)

theorem bare_high (hc : 0 ≤ c) (hw : (side p:ℝ) ≤ R * side n) :
    ∀ᶠ k in atTop, (bare p k c ^ side n).trace ≤ reserve c R * bulk c p ^ side n := by
  have ho : freeZ 0 c n p < reserve c R * bulk c p ^ side n := by
    apply (charge_le hc hw).trans_lt
    rw [reserve,mul_assoc (c+2)]
    exact lt_mul_of_one_lt_left (mul_pos (Real.exp_pos _) (pow_pos (bulk_pos hc p) _))
      (show 1 < c+2 by linarith)
  filter_upwards [(empty c n p).eventually_lt_const ho] with k hk
  rw [trace_bare hc]
  exact hk.le

theorem ren_gap (hc : 0 ≤ c) (hR : 1 ≤ R) (hl : Even l)
    (he : side n = 2*l+2*g+2*d) (hg : side n ≤ 8*g) (hd : 8*(l+g) ≤ 3*side n) (k : ℕ) :
    ren n k c l g d / reserve c R ≤
      avg c n n k (fun a => amp (stair (first n)) a) - avg c n n k (fun a => winding a ^ 2) := by
  have ht : side n = 2*(l+g+d) := by omega
  apply le_trans _ (pair_clip hc ht hl he hg hd n k)
  rw [ren,← he,div_div]
  have hp := bulk_pos hc n
  have hb := reserve_pos hc R
  apply div_le_div_of_nonneg_left (H_nn ..) (freeZ_pos ..)
  rw [mul_comm]
  exact (le_mul_of_one_le_left (freeZ_pos ..).le (show 1 ≤ c+1 by linarith)).trans
    (reserve_Z hc (le_mul_of_one_le_left (side_pos n).le hR))

end Clock
end Half
