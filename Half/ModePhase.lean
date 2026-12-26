module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite modes on a square with a fixed even period. No continuum limit is used. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half



namespace Modes

open scoped ComplexConjugate

variable {n K : ℕ} {x : ℝ}


abbrev G (n : ℕ) := ZMod n × ZMod n
variable [NeZero n]

def step (b : Bool) : G n := if b then (0,1) else (1,0)

def χ (k y : G n) := ZMod.stdAddChar (k.1*y.1 + k.2*y.2)

theorem card (n : ℕ) [NeZero n] : Fintype.card (G n) = n^2 := by
  simp [G,ZMod.card,sq]

theorem sym (k y : G n) : χ k y = χ y k := by simp [χ,mul_comm]

@[simp] theorem χ_zero (k : G n) : χ k 0 = 1 := by simp [χ]

theorem χ_add (k y z : G n) : χ k (y+z) = χ k y * χ k z := by
  simp only [χ,Prod.fst_add,Prod.snd_add,← AddChar.map_add_eq_mul]
  congr 1; ring

theorem χ_sum (k l y : G n) : χ (k+l) y = χ k y * χ l y := by
  rw [sym,χ_add,sym y k,sym y l]

@[simp] theorem χ_norm (k y : G n) : ‖χ k y‖ = 1 := by
  simp [χ,ZMod.stdAddChar_apply]

theorem χ_pair (k y : G n) : χ k y * conj (χ k y) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,χ_norm]
  norm_num

theorem χ_neg (k y : G n) : χ k (-y) = conj (χ k y) := by
  apply mul_left_cancel₀ (show χ k y ≠ 0 by simp [← norm_ne_zero_iff])
  rw [← χ_add,add_neg_cancel,χ_zero,χ_pair]

theorem χ_sub (k y z : G n) : χ k (y-z) = χ k y * conj (χ k z) := by
  rw [sub_eq_add_neg,χ_add,χ_neg]

theorem χ_nsmul (k y : G n) (i : ℕ) : χ k (i • y) = χ k y ^ i := by
  induction i with
  | zero => simp
  | succ i h => rw [succ_nsmul,χ_add,h,pow_succ]

theorem separates {y : G n} (h : ∀ k : G n, χ k y = 1) : y = 0 := by
  apply Prod.ext
  · have hh := h (1,0)
    apply ZMod.injective_stdAddChar
    simpa [χ] using hh
  have hh := h (0,1)
  apply ZMod.injective_stdAddChar
  simpa [χ] using hh

theorem orthogonal (y : G n) :
    ∑ k, χ k y = if y = 0 then (n:ℂ)^2 else 0 := by
  split
  · subst y; simp [sq]
  rename_i h
  obtain ⟨a,ha⟩ := not_forall.mp (mt separates h)
  apply (mul_eq_zero.mp (show (χ a y - 1) * ∑ k, χ k y = 0 from ?_)).resolve_left (sub_ne_zero.mpr ha)
  rw [sub_mul,one_mul,Finset.mul_sum]
  simp only [← χ_sum]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addLeft a) (fun k => χ k y))

end Modes
end Half
