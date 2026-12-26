module

public import Half.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Polarization in the sum and the difference of two test vectors. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Form

open Matrix
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {A B T : Mat I ℝ}
  {x y s t r c d : ℝ} {u v w z : I → ℝ} {m n : ℕ}


section
omit [DecidableEq I]

theorem Bdd.scaled (h : Bdd A c) (hx : 0 ≤ x) : Bdd (x • A) (x*c) := by
  intro u v
  rw [read,smul_mulVec,dotProduct_smul,smul_eq_mul,mul_left_comm,mul_assoc x c]
  exact mul_le_mul_of_nonneg_left (h u v) hx

theorem Bdd.neg (h : Bdd A c) : Bdd (-A) c := by
  intro u v
  have he := h (-u) v
  simpa [read,size,neg_mulVec] using he

theorem Bdd.ab (h : Bdd A c) (u v : I → ℝ) :
    |2 * read u A v| ≤ c * (size u + size v) := by
  rw [abs_le]
  refine ⟨?_,h u v⟩
  have he := h.neg u v
  simp only [read,neg_mulVec,dotProduct_neg,mul_neg] at he
  exact neg_le.mp he

def pair (A : Mat I ℝ) (w z : I → ℝ) (x : ℝ) :=
  read (w + x • z) A (w - x • z)

theorem parallelogram (w z : I → ℝ) (x : ℝ) :
    size (w + x • z) + size (w - x • z) = 2*(size w + x^2 * size z) := by
  rw [← size_smul]
  simp only [size,sub_dotProduct,add_dotProduct,dotProduct_add,dotProduct_sub]
  ring

theorem Bdd.pair (h : Bdd A c) (w z : I → ℝ) (x : ℝ) :
    Form.pair A w z x ≤ c * (size w + x^2 * size z) := by
  have hh := h (w + x • z) (w - x • z)
  rw [parallelogram] at hh
  unfold Form.pair
  linarith only [hh]

theorem paired (h : ∀ w z : I → ℝ, pair A w z x ≤ c * (size w + x^2 * size z))
    (hx : 0 < x) : Bdd A c := by
  intro u v
  let w := (1/2 : ℝ) • (u + v)
  let z := x⁻¹ • ((1/2:ℝ) • (u - v))
  have a : w + x • z = u := by unfold w z; rw [smul_inv_smul₀ hx.ne']; module
  have b : w - x • z = v := by unfold w z; rw [smul_inv_smul₀ hx.ne']; module
  have hh := parallelogram w z x
  rw [a,b] at hh
  have ht := h w z
  rw [pair,a,b] at ht
  rw [hh]
  linarith only [ht]

theorem pair_eval (A : Mat I ℝ) (w z : I → ℝ) (x : ℝ) :
    pair A w z x = read w A w + x * (read z A w - read w A z) - x^2 * read z A z := by
  simp only [pair,read,mulVec_sub,mulVec_smul,add_dotProduct,smul_dotProduct,
    dotProduct_sub,dotProduct_smul,smul_eq_mul]
  ring

theorem pair_add (A B : Mat I ℝ) (w z : I → ℝ) (x : ℝ) :
    pair (A+B) w z x = pair A w z x + pair B w z x := by
  simp only [pair,read,add_mulVec,dotProduct_add]

theorem pair_smul (A : Mat I ℝ) (w z : I → ℝ) (x t : ℝ) :
    pair (t • A) w z x = t * pair A w z x := by
  simp only [pair,read,smul_mulVec,dotProduct_smul,smul_eq_mul]

end

end Form
end Half
