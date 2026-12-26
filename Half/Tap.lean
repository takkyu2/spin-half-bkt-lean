module

public import Half.TestFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Binary weak measurements. The exact first moment is sine, the overlap is a product of cosines. -/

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


def amp (w : ℝ) (b : Bool) : ℝ :=
  (Real.cos (w/2) + sign b * Real.sin (w/2)) / Real.sqrt 2

theorem amp_inner (w v : ℝ) :
    ∑ b, amp w b * amp v b = Real.cos ((w - v)/2) := by
  rw [Fintype.sum_bool,sub_div,Real.cos_sub]
  simp only [amp,sign,Bool.false_eq_true,↓reduceIte]
  have ht : Real.sqrt 2 ^2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  rw [ht]
  ring

theorem amp_signal (w : ℝ) :
    ∑ b, sign b * (amp w b * amp w b) = Real.sin w := by
  have hs : Real.sin w = 2 * Real.sin (w/2) * Real.cos (w/2) := by
    rw [← Real.sin_two_mul,mul_div_cancel₀ _ (by norm_num)]
  rw [Fintype.sum_bool,hs]
  simp only [amp,sign,Bool.false_eq_true,↓reduceIte]
  have ht : Real.sqrt 2 ^2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith

def tap (w : U → ℝ) (ξ : State U) := ∏ u, amp (w u) (ξ u)

theorem tap_inner (w v : U → ℝ) :
    ∑ ξ, tap w ξ * tap v ξ = ∏ u, Real.cos ((w u - v u)/2) := by
  classical
  simp only [tap,← Finset.prod_mul_distrib,← amp_inner,Fintype.prod_sum]

theorem tap_unit (w : U → ℝ) : ∑ ξ, tap w ξ * tap w ξ = 1 := by
  simp [tap_inner]

theorem tap_signal (w : U → ℝ) (u : U) :
    ∑ ξ, sign (ξ u) * (tap w ξ * tap w ξ) = Real.sin (w u) := by
  classical
  let f (v : U) (b : Bool) := (if u = v then sign b else 1) * (amp (w v) b * amp (w v) b)
  have he (v : U) : ∑ b, f v b = if u = v then Real.sin (w v) else 1 := by
    by_cases hv : u = v
    · simpa only [f,hv,↓reduceIte] using amp_signal (w v)
    simp only [f,hv,↓reduceIte,one_mul,amp_inner,sub_self,zero_div,Real.cos_zero]
  rw [show Real.sin (w u) = ∏ v, ∑ b, f v b by simp only [he,Fintype.prod_ite_eq],
    Fintype.prod_sum]
  refine sum_congr rfl fun ξ _ => ?_
  simp only [f,Finset.prod_mul_distrib,Fintype.prod_ite_eq,tap]

def probe (W : U → I → ℝ) (ξ : State U) : Mat I ℝ :=
  diagonal (fun i => tap (fun u => W u i) ξ)

theorem probe_sum (W : U → I → ℝ) : ∑ ξ, (probe W ξ)ᵀ * probe W ξ = 1 := by
  ext i j
  by_cases he : i = j
  · subst j
    simp only [Matrix.sum_apply,probe,diagonal_transpose,diagonal_mul_diagonal,diagonal_apply_eq,
      tap_unit,Matrix.one_apply_eq]
  simp [Matrix.sum_apply,probe,he]

theorem probe_small (W : U → I → ℝ) (ξ : State U) : Small (probe W ξ) := by
  refine small_d _ fun i => ?_
  rw [sq]
  exact (single_le_sum (f := fun z => tap (fun u => W u i) z * tap (fun u => W u i) z)
    (fun _ _ => mul_self_nonneg _) (mem_univ ξ)).trans (tap_unit _).le

end Polar
end Half
