module

public import Half.Quantized
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Propagating a nonzero bounded-test correlation across a fixed number of doublings. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

open Cylinder

variable {l s g d h : ℕ} {r R B : ℝ}

theorem ren_seed (hc : 0 ≤ c) (he : 3*l+s = side n) (hs : 2 ≤ s)
    (hR : 1 ≤ R) (hw : side n ≤ 2*s) (hr : 0 < r)
    (hv : ∀ᶠ k in atTop, signal r ≤ avg c n n k
      (fun a => band l l a * sine (clip (3*l) s (reel a)))) :
    ∀ᶠ k in atTop, signal r ^ 2 / reserve c R ≤ ren n k c l l l := by
  let t := 2*s-4
  have ht : side t = 2*s := by unfold side t; omega
  have hz : (side n:ℝ) ≤ R * side t := by
    refine le_trans ?_ (le_mul_of_one_le_left (side_pos t).le hR)
    exact_mod_cast (show side n ≤ side t by omega)
  have hp := bulk_pos hc n
  have hb := reserve_pos hc R
  have hf := signal_pos hr
  filter_upwards [hv,bare_high hc hz] with k hk hk'
  rw [avg_def,le_div_iff₀ (freeZ_pos ..)] at hk
  rw [ht] at hk'
  have hh := (pow_le_pow_left₀ (mul_pos hf (pow_pos hp _)).le
    ((mul_le_mul_of_nonneg_left (Cylinder.floor hc n n) hf.le).trans hk) 2).trans
    ((sine_control hc he k).trans (mul_le_mul_of_nonneg_left hk' (H_nn ..)))
  rw [mul_pow,← pow_mul,show side n*2 = 2*l+2*l+2*l+2*s by omega,pow_add _ _ (2*s),
    ← mul_assoc,← mul_assoc] at hh
  rw [ren,div_le_div_iff₀ hb (pow_pos hp _)]
  exact le_of_mul_le_mul_right hh (pow_pos hp _)

def boost (B a : ℝ) : ℕ → ℝ
  | 0 => a
  | j+1 => (boost B a j)^2 / B

theorem boost_pos {x : ℝ} (hB : 0 < B) (hx : 0 < x) (j : ℕ) : 0 < boost B x j := by
  induction j with
  | zero => exact hx
  | succ j ih => exact div_pos (pow_pos ih 2) hB

theorem boosted (hc : 0 ≤ c) (hb : 0 < B)
    (hu : ∀ᶠ k in atTop, ren p k c l 0 0 ≤ B)
    (hr : 0 < r) (hv : ∀ᶠ k in atTop, r ≤ ren p k c l l l) (j : ℕ) :
    ∀ᶠ k in atTop, boost B r j ≤ ren p k c l (2^j*l) (2^j*l) := by
  induction j with
  | zero => simpa only [boost,pow_zero,one_mul]
  | succ j ih =>
    filter_upwards [ih,hu] with k hk hh
    let a := 2^j*l
    have he : 2^(j+1)*l = 2*a := by rw [pow_succ']; exact mul_assoc ..
    rw [boost,he,div_le_iff₀ hb,mul_comm _ B]
    exact (pow_le_pow_left₀ (boost_pos hb hr _).le hk 2).trans
      ((ren_mid hc (zero_add (2*a)) (add_zero (2*a)) p k l).trans
        (mul_le_mul_of_nonneg_right hh (ren_nn hc ..)))

theorem shift_out (hc : 0 ≤ c) (hb : 0 < B) (hr : 0 < r) (hd : d ≤ g)
    (hu : ∀ᶠ k in atTop, ren p k c l g (2*g-d) ≤ B)
    (hv : ∀ᶠ k in atTop, r ≤ ren p k c l g g) :
    ∀ᶠ k in atTop, r^2 / B ≤ ren p k c l g d := by
  filter_upwards [hu,hv] with k hk hvk
  rw [div_le_iff₀ hb]
  exact (pow_le_pow_left₀ hr.le hvk 2).trans
    ((ren_mid hc (show g+g = 2*g by omega) (show 2*g-d+d = 2*g by omega) p k l).trans
      (mul_le_mul_of_nonneg_left hk (ren_nn hc ..)))

end Clock
end Half
