module

public import Half.Padding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Restoring physical units in the two finite-trace estimates. -/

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


theorem scale_pad (A B : Mat I ℝ) (s : ℝ) (n : ℕ) :
    moment ((s⁻¹ • B) * ((s^2)⁻¹ • A) * (s⁻¹ • B)) (2*n) =
      (s^(16*n))⁻¹ * moment (B*A*B) (2*n) := by
  have he : (s⁻¹ • B) * ((s^2)⁻¹ • A) * (s⁻¹ • B) = (s^4)⁻¹ • (B*A*B) := by
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    congr 1
    ring
  rw [he,moment_scale,inv_pow,← pow_mul,show 4*(2*(2*n)) = 16*n by omega]

theorem restore (hs : 0 < s) (A B : Mat I ℝ) (n : ℕ)
    (h : moment ((s⁻¹ • B) * ((s^2)⁻¹ • A) * (s⁻¹ • B)) (2*n) ≤
      c * ((s⁻¹ • B)^(16*n)).trace + d * ((s⁻¹ • B)^(2*n)).trace) :
    moment (B*A*B) (2*n) ≤ c * (B^(16*n)).trace + d * (s^(14*n) * (B^(2*n)).trace) := by
  rw [scale_pad,smul_pow,smul_pow,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,
    inv_pow,inv_pow,inv_mul_le_iff₀ (by positivity)] at h
  refine h.trans_eq ?_
  have he : s^(16*n) * (s^(2*n))⁻¹ = s^(14*n) := by
    rw [show 16*n = 14*n+2*n by omega,pow_add,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  rw [mul_add,mul_left_comm _ c,mul_left_comm _ d,← mul_assoc _ _ (B^(16*n)).trace,
    ← mul_assoc _ _ (B^(2*n)).trace,he,mul_inv_cancel₀ (by positivity),one_mul]

theorem restore_blank (h : Bdd A c) (hc : 0 < c) (hb : Bdd B d) (hd : 0 < d)
    (hB : B.IsSymm) (m : ℕ) :
    moment (B*A*B) m ≤ (c*d)^(2*m) * (B^(2*m)).trace := by
  rw [Matrix.mul_assoc,pow_mul,← moment_symm hB]
  exact blank (h.prod hb hc hd) (by positivity) _ m

end Form
end Half
