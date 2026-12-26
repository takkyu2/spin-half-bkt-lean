module

public import Half.Pin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A four-factor trace estimate with a Hilbert-Schmidt bound uniform in the opposite observed path. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

open scoped Matrix
open Cylinder

namespace Cut

variable {l m b g d h i j : ℕ}


variable {I V : Type} [Fintype I] [Fintype V] {A C : V → Mat I ℝ} {B D : Mat I ℝ}
  {R : ℝ}

def envelope (R : ℝ) (D B : Mat I ℝ) : Mat I ℝ :=
  Matrix.of fun i j => Real.sqrt (R * (∑ a, (D i a)^2) * (∑ b, (B b j)^2))

theorem entries {M : Mat I ℝ} (hM : size2 M ≤ R) (i j : I) :
    (D * M * B) i j ≤ envelope R D B i j := by
  have he : (D*M*B) i j = ∑ x : I × I, M x.1 x.2 * (D i x.1 * B x.2 j) := by
    simp only [Fintype.sum_prod_type,Matrix.mul_apply,Finset.sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he,envelope,Matrix.of_apply]
  refine Real.le_sqrt_of_sq_le ?_
  refine (sum_mul_sq_le_sq_mul_sq ..).trans ?_
  rw [← size_sum,show ∑ x : I × I, (D i x.1 * B x.2 j)^2 =
    (∑ a, D i a ^ 2) * ∑ b, B b j ^ 2 by
      simp only [Fintype.sum_prod_type,mul_pow,← Finset.mul_sum,← Finset.sum_mul],mul_assoc]
  exact mul_le_mul_of_nonneg_right hM (by positivity)

theorem envelope_size (hR : 0 ≤ R) (D B : Mat I ℝ) :
    size2 (envelope R D B) = R * size2 D * size2 B := by
  have he (i j : I) : (envelope R D B i j)^2 =
      R * (∑ a, D i a^2) * (∑ b, B b j^2) := Real.sq_sqrt (by positivity)
  simp only [size_sum,he,Fintype.sum_prod_type]
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  rw [show ∑ j, ∑ b, B b j ^ 2 = ∑ b, ∑ j, B b j ^ 2 from sum_comm]

theorem adaptive (B D : Mat I ℝ) (hR : 0 ≤ R) (hA : ∀ v, size2 (A v) ≤ R)
    (hC : ∀ v, PositiveEntries (C v)) {z : ℝ} (hz : 0 ≤ z)
    (he : size2 (∑ v, C v) * (R * size2 D * size2 B) ≤ z^2) :
    ∑ v, (A v * B * C v * D).trace ≤ z := by
  have h := cs' (∑ v, C v) (envelope R D B)
  rw [envelope_size hR] at h
  have hu := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hz (h.trans he)
  rw [Finset.sum_mul,trace_sum] at hu
  refine le_trans (sum_le_sum fun v _ => ?_) hu
  rw [Matrix.mul_assoc (A v * B),trace_mul_comm,Matrix.mul_assoc,← Matrix.mul_assoc D]
  simp only [trace,diag_apply,Matrix.mul_apply]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have ht := mul_le_mul_of_nonneg_left (entries (D := D) (B := B) (hA v) j i) (hC v i j)
  simpa only [Matrix.mul_apply] using ht

end Cut


end Clock
end Half
