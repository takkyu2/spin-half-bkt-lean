module

public import Half.Feed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Matrix elements of the spin flips and exact measurement increments. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Polar

open Matrix NormedSpace
open scoped Matrix

variable {X Y E I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [Fintype I] [DecidableEq I] {n p : ℕ} {b r : ℝ}

variable {U : Type} [Fintype U]


def flipPair (x y : X) := s x true * s y true
def zz (x y : X) := (s x false * s y false) * flipPair x y

theorem flat_flip (x y : X) : Flat (flipPair x y) := (flat_s ..).mul (flat_s ..)
theorem flat_zz (x y : X) : Flat (zz x y) := ((flat_s ..).mul (flat_s ..)).mul (flat_flip ..)

theorem flip_change {x : X} {i j : State X} (h : s x true i j ≠ 0) (v : X → ℝ) :
    test v i - test v j = 2 * v x * spinValue x i := by
  simp only [s,slot_apply] at h
  split at h <;> [skip; contradiction]
  rename_i hh
  have hx : i x = !j x := by
    simp only [pauli,↓reduceIte,Matrix.of_apply,ne_eq,ite_eq_right_iff,one_ne_zero,
      imp_false,not_not] at h
    exact h
  have he : spinValue x j = -spinValue x i := by
    unfold spinValue
    rw [hx]; cases j x <;> simp [sign]
  rw [test,test,← sum_sub_distrib,sum_eq_single x]
  · rw [he]; ring
  · intro z _ hz
    simp [spinValue,hh z hz]
  simp

theorem pair_change {x y : X} {i j : State X} (hxy : x ≠ y) (h : flipPair x y i j ≠ 0)
    (v : X → ℝ) :
    (test v i - test v j)/2 = v x * spinValue x i + v y * spinValue y i := by
  rw [flipPair,Matrix.mul_apply] at h
  obtain ⟨l,_,hl⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hl
  have ha := flip_change hx v
  have hb := flip_change hy v
  have hs : spinValue y i = spinValue y l := by
    rw [s,slot_apply] at hx
    split at hx <;> [skip; contradiction]
    rename_i hh
    simp [spinValue,hh y hxy.symm]
  rw [hs]
  linarith

theorem zz_entry (x y : X) (i j : State X) :
    zz x y i j = spinValue x i * spinValue y i * flipPair x y i j := by
  rw [zz,spin_d,spin_d,diagonal_mul_diagonal,diagonal_mul]

theorem noise_entry (W : U → I → ℝ) (A : Mat I ℝ) (i j : I) :
    noise W A i j = (1 - ∏ u, Real.cos ((W u i - W u j)/2)) * A i j := by
  simp only [noise,gain,Matrix.sub_apply,Matrix.sum_apply,probe,diagonal_transpose,
    Matrix.mul_diagonal,Matrix.diagonal_mul,← tap_inner,sub_mul,one_mul,Finset.sum_mul]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem noise_sum (W : U → I → ℝ) (A : E → Mat I ℝ) :
    noise W (∑ e, A e) = ∑ e, noise W (A e) := by
  ext i j
  simp only [noise_entry,Matrix.sum_apply,Finset.mul_sum]

theorem noise_base (W : U → State X → ℝ) (x y : X) :
    noise W (base x y) = noise W (flipPair x y) := by
  ext i j
  by_cases h : i = j
  · subst j; simp [noise_entry]
  simp [noise_entry,base,flipPair,spin_d,h]

end Polar
end Half
