module

public import Half.ModePhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cosine dispersion and the rotated coordinates used in the moment formula. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half



namespace Modes

open scoped ComplexConjugate

variable {n K : ℕ} {x : ℝ}

variable [NeZero n]


def axis (k : G n) (b : Bool) : ℝ := (χ k (step b)).re
def γ (k : G n) := (axis k false + axis k true) / 2

theorem abs_axis (k : G n) (b : Bool) : |axis k b| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (χ_norm k (step b)).le

theorem abs_gamma (k : G n) : |γ k| ≤ 1 := by
  rw [γ,abs_le]
  constructor <;> linarith [abs_le.mp (abs_axis k false),abs_le.mp (abs_axis k true)]

theorem ex_pair (k : G n) (b : Bool) :
    χ k (step b) + χ k (-step b) = 2 * (axis k b : ℂ) := by
  rw [χ_neg,Complex.add_conj,axis]
  simp

def up (n : ℕ) : G n := step false + step true
def down (n : ℕ) : G n := step false - step true

theorem factor (k : G n) :
    (χ k (up n) + 1) * (χ k (down n) + 1) * χ k (-step false) = 4 * (γ k : ℂ) := by
  calc
    _ = χ k (step false) + χ k (-step false) + (χ k (step true) + χ k (-step true)) := by
      rw [add_mul,one_mul,mul_add,mul_one,add_mul,add_mul,add_mul,one_mul,
        ← χ_add,← χ_add,← χ_add,← χ_add]
      unfold up down
      rw [show (step false + step true + (step false - step true) + -step false : G n) =
          step false by abel,
        show (step false + step true + -step false : G n) = step true by abel,
        show (step false - step true + -step false : G n) = -step true by abel]
      ring
    _ = _ := by rw [ex_pair,ex_pair,γ]; push_cast; ring

def index (n m i j : ℕ) : G n := i • up n + j • down n + m • (-step false)

theorem index_zero {m i j : ℕ} (hn : 2*m < n) (hi : i ≤ m) (hj : j ≤ m) :
    index n m i j = 0 ↔ i+j=m ∧ i=j := by
  have he (p q : ℕ) (hp : p < n) (hq : q < n) : (p : ZMod n) = ↑q ↔ p = q := by
    rw [← (ZMod.val_injective n).eq_iff,ZMod.val_natCast_of_lt hp,ZMod.val_natCast_of_lt hq]
  simp [index,up,down,step,Prod.ext_iff,← sub_eq_add_neg,← Nat.cast_add]
  rw [sub_eq_zero, sub_eq_zero,he _ _ (by omega) (by omega),he i j (by omega) (by omega)]

end Modes
end Half
