module

public import Half.Magnet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Contrasts of child and parent averages on an aligned dyadic square. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY hiding step

namespace Polar

open Matrix NormedSpace
open scoped Matrix

variable {X Y E I : Type} [Fintype X] [DecidableEq X] [Fintype Y]
  [Fintype E] [Fintype I] [DecidableEq I] {n p : ℕ} {b r : ℝ}

variable {U : Type} [Fintype U]

open Modes

variable [NeZero n] {T : Mesh X} {j : G n ↪ X} {ρ : M X} {K : ℕ}

variable {a m l : ℕ} [NeZero a] [NeZero m] [NeZero l] [NeZero p]

variable {J : U → G n ↪ X} {D : ℝ}


def unitMass (n : ℕ) (_ : G n) := 1/(n:ℝ)^2

theorem mass_total (n : ℕ) [NeZero n] : ∑ y, unitMass n y = 1 := by
  have hn := NeZero.pos n
  rw [show (∑ y, unitMass n y) = ∑ _ : G n, 1/(n:ℝ)^2 from rfl,
    sum_const,card_univ,Modes.card,nsmul_eq_mul,Nat.cast_pow]
  field_simp

omit [Fintype X] [DecidableEq X] in
theorem mass_action (j : G n ↪ X) (i : State X) :
    ∑ y, unitMass n y * spins j i y = magnet j i := by
  simp only [unitMass,← Finset.mul_sum,magnet,Modes.mean,div_eq_inv_mul,mul_one]

def contrast (h : n = a*2) (z : G 2) (y : G n) :=
  (put (cell h h z) (unitMass a) y - unitMass n y)/4

theorem contrast_total (h : n = a*2) (z : G 2) : ∑ y, contrast h z y = 0 := by
  have he := put_sum (cell h h z) (unitMass a) (fun _ => 1)
  simp only [mul_one,mass_total] at he
  simp only [contrast,← Finset.sum_div,sum_sub_distrib,he,mass_total,sub_self,zero_div]

theorem contrast_size (h : n = a*2) (z : G 2) (y : G n) :
    |contrast h z y| ≤ 1/(n:ℝ)^2 := by
  have ha := NeZero.pos a
  have ht : 1/(a:ℝ)^2 = 4 * (1/(n:ℝ)^2) := by
    rw [show (n:ℝ) = a*2 by exact_mod_cast h]; field_simp; norm_num
  have he : 0 ≤ (1/(n:ℝ)^2) := by positivity
  rw [contrast,abs_le]
  by_cases hy : ∃ w, cell h h z w = y
  · obtain ⟨w,rfl⟩ := hy
    rw [put_here,unitMass,unitMass,ht]
    constructor <;> linarith
  push Not at hy
  rw [put_out _ hy,unitMass]
  constructor <;> linarith

theorem contrast_test (h : n = a*2) (z : G 2) (j : G n ↪ X) (i : State X) :
    test (put j (contrast h z)) i = (magnet (sub h j z) i - magnet j i)/4 := by
  rw [test_put]
  simp only [contrast,div_mul_eq_mul_div,sub_mul,← Finset.sum_div,sum_sub_distrib,
    put_sum,mass_action]
  rw [← mass_action (sub h j z)]
  rfl

omit [Fintype X] [DecidableEq X] in
theorem four_magnet (h : n = a*2) (j : G n ↪ X) (i : State X) :
    ∑ z : G 2, magnet (sub h j z) i = 4 * magnet j i := by
  have ha := NeZero.pos a
  unfold magnet Modes.mean
  rw [tiling_sum h h (spins j i),← Finset.sum_div,show (n:ℝ) = a*2 by exact_mod_cast h]
  have he (z : G 2) (y : G a) : spins (sub h j z) i y = spins j i (cell h h z y) := rfl
  simp only [he]
  field_simp
  norm_num

end Polar
end Half
