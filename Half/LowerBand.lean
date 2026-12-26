module

public import Half.UpperBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! The unused columns control the lower end of the spectrum with geometric decay. -/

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

variable {L Q D : Mat I ℝ}


theorem soft (h : Polar.Square D) (ha : size (Aᵀ *ᵥ u) ≤ c^2 * read u D u)
    (hu : size u = 1) (m : ℕ) :
    size (Aᵀ *ᵥ u)^m ≤ (c^2)^m * read u (D^m) u := by
  have hh := jensen h (show 0 < size u by rw [hu]; norm_num) m
  rw [hu,div_one,div_one] at hh
  refine (pow_le_pow_left₀ (size_nn _) ha _).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

omit [DecidableEq I] in
theorem length_base (h : Bdd B c) (hc : 0 < c) (A : Mat I ℝ) (u : I → ℝ) :
    size ((A*B)ᵀ *ᵥ u) ≤ c^2 * read u (A*Aᵀ) u := by
  rw [transpose_mul,← mulVec_mulVec,← length]
  exact h.tr.image hc _

theorem blank (h : Bdd B c) (hc : 0 < c) (A : Mat I ℝ) (m : ℕ) :
    moment (A*B) m ≤ (c^2)^m * moment A m := by
  let f := leftFrame (A*B)
  rw [moment,f.tr,moment,← basis_sum f,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hh := soft (left A) (length_base h hc A _) (f.unit i) m
  have he := f.eval 1 i
  rw [pow_one,pow_one] at he
  rwa [length,he] at hh

theorem lower (h : Polar.Square D) (ha : size (Aᵀ *ᵥ u) ≤ (3/2:ℝ)^2 * read u D u)
    (hu : size u = 1) (hl : size (Aᵀ *ᵥ u) ≤ 1/4) (n : ℕ) :
    size (Aᵀ *ᵥ u)^(2*n) ≤ (3/4:ℝ)^n * read u (D^n) u := by
  rw [two_mul,pow_add]
  refine (mul_le_mul (pow_le_pow_left₀ (size_nn _) hl n) (soft h ha hu n)
    (pow_nonneg (size_nn _) n) (by positivity)).trans ?_
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by norm_num) _)
    (square_nn (square_pow h _) _)

theorem above (hp : Profile T L Q) (ht : Taylor A T L Q x)
    (hx : 0 < x) (hs : Small x) (hu : size u = 1) (hh : 1/4 ≤ size (Aᵀ *ᵥ u)) (m : ℕ) :
    size (Aᵀ *ᵥ u)^m ≤ Real.exp (10^11*x^2)^(2*m) *
      (4*read u (T^(2*m)) u + 16*read u (A*T^(2*m)*Aᵀ) u) := by
  let y := Aᵀ *ᵥ u
  let s := Real.sqrt (size y)
  have he : s^2 = size y := Real.sq_sqrt (size_nn _)
  have hc : 1/2 ≤ s := by nlinarith only [he,Real.sqrt_nonneg (size y),hh]
  have hs' : 0 < s := by linarith only [hc]
  let v := s⁻¹ • y
  have hv : size v = 1 := by
    rw [show v = s⁻¹ • y from rfl,size_smul,← he,inv_pow,inv_mul_cancel₀ (by positivity)]
  have hr : read u A v = s := by
    rw [read,dotProduct_mulVec,← mulVec_transpose,show v = s⁻¹ • y from rfl,
      dotProduct_smul,smul_eq_mul]
    change s⁻¹ * size y = s
    rw [← he,sq,inv_mul_cancel_left₀ hs'.ne']
  change size y ^ m ≤ _
  rw [← he,← pow_mul]
  refine (large hp ht hx hs hu hv hr hc _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← compose]
  have hv' (B : Mat I ℝ) : read v B v = s⁻¹^2 * read y B y := by
    unfold v read; rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]; ring
  rw [hv']
  have hx' := mul_le_mul_of_nonneg_right
    (show s⁻¹ ^2 ≤ 4 by rw [inv_pow,← one_div,div_le_iff₀ (by positivity)]; nlinarith)
    (square_nn (square_pow hp.start (2*m)) y)
  linarith only [hx']

end Form
end Half
