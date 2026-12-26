module

public import Half.TestPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The quadratic part of a strip with a skew first derivative. -/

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

theorem cross (h : Bdd A 100) (w z : I → ℝ) :
    read z A w - read w A z ≤ (10^5:ℝ) * size w + size z/8 := by
  have hz := h z ((10^3:ℝ) • w)
  have hw := h.neg ((10^3:ℝ) • w) z
  rw [size_smul,read,mulVec_smul,dotProduct_smul,smul_eq_mul] at hz
  rw [size_smul,read,neg_mulVec,smul_dotProduct,smul_eq_mul,dotProduct_neg] at hw
  rw [read,read]
  linarith only [hw,hz,size_nn z]

theorem skew_diag (h : Aᵀ = -A) (w : I → ℝ) : read w A w = 0 := by
  have hh := flip A w w
  rw [h,read,neg_mulVec,dotProduct_neg,read] at hh
  unfold read
  linarith only [hh]

def slope (T L Q : Mat I ℝ) (w z : I → ℝ) :=
  -read z T z + (read z L w - read w L z) + read w Q w

variable {L Q : Mat I ℝ}

theorem slope_le (ht : Polar.Square T) (hl : Bdd L 100) (hq : Bdd Q 100)
    (w z : I → ℝ) : slope T L Q w z ≤ 2*10^5 * size w + size z / 8 := by
  unfold slope
  linarith only [cross hl w z,hq.diag w,square_nn ht z,size_nn w]

theorem exact_part (ht : Polar.Square T) (hl : Lᵀ = -L) (hq : Qᵀ = Q)
    (w z : I → ℝ) (x : ℝ) :
    pair (T + x • L + x^2 • Q) w z x =
      read w T w + x^2 * slope T L Q w z - x^4 * read z Q z := by
  have h (A : Mat I ℝ) (he : Aᵀ = A) : read z A w = read w A z :=
    by simpa only [he] using flip A z w
  simp only [pair_add,pair_smul]
  simp only [pair_eval,h T ht.symm.eq,h Q hq,skew_diag hl,slope]
  ring

def Taylor (A T L Q : Mat I ℝ) (x : ℝ) :=
  Bdd (A - (T + x • L + x^2 • Q)) (10000*x^3)

theorem Taylor.eval (ht : Polar.Square T) (hl : Lᵀ = -L) (hq : Qᵀ = Q)
    (hb : Bdd Q 100) (ha : Taylor A T L Q x) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (w z : I → ℝ) :
    |pair A w z x - (read w T w + x^2 * slope T L Q w z)| ≤
      20000*x^3 * (size w + x*size z) := by
  have hp := Bdd.pair ha w z x
  have hm := (Bdd.neg ha).pair w z x
  have he (X Y : Mat I ℝ) : pair (X-Y) w z x = pair X w z x - pair Y w z x := by
    simp only [pair,read,sub_mulVec,dotProduct_sub]
  rw [neg_sub,he,exact_part ht hl hq] at hm
  rw [he,exact_part ht hl hq] at hp
  have hn := hb.neg.diag z
  rw [read,neg_mulVec,dotProduct_neg] at hn
  have hn' : - read z Q z ≤ 100 * size z := hn
  have hu : x^5 * size z ≤ x^4 * size z :=
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx hx' (by decide)) (size_nn _)
  rw [abs_le]
  constructor <;> linarith only [hp,hm,hu,
    mul_nonneg (pow_nonneg hx 4) (size_nn z),
    mul_le_mul_of_nonneg_left (hb.diag z) (by positivity : 0 ≤ x^4),
    mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ x^4),
    mul_nonneg (pow_nonneg hx 3) (size_nn w)]

end

end Form
end Half
