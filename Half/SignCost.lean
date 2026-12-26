module

public import Half.RealTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Termwise sign comparison and a two-sided exponential penalty for odd signed flux. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Mix

open Matrix NormedSpace

variable {X E D I : Type} [Fintype X] [DecidableEq X] [Fintype E] [Fintype D] [DecidableEq D]
  [Fintype I] {c : ℝ} {n p : ℕ}

variable {M : I → Mat D ℂ} {s u : I → ℂ}

theorem signed (hc : 0 ≤ c) (h : TraceGood M) (hu : ∀ i, ‖u i‖ ≤ 1)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    |realZ c M u - realZ c M (fun i => s i * u i)| ≤
      realZ c M (fun _ => 1) - realZ c M s := by
  have hh (e : ℝ) (he : |e| ≤ 1) :
      e * (realZ c M u - realZ c M (fun i => s i * u i)) ≤
        realZ c M (fun _ => 1) - realZ c M s := by
    apply hasSum_le _ (((realZ_sum c h u).sub (realZ_sum c h _)).mul_left e)
      ((realZ_sum c h _).sub (realZ_sum c h _))
    intro k
    rw [← sum_sub_distrib,← sum_sub_distrib,Finset.mul_sum]
    refine sum_le_sum fun p _ => ?_
    rw [wordProd_mul,wordProd_one,Complex.one_re]
    rcases wordProd_sign hs (List.ofFn p) with ht|ht
    · rw [ht,one_mul,Complex.one_re,sub_self,sub_self,mul_zero]
    rw [ht,neg_one_mul,Complex.neg_re,Complex.neg_re,Complex.one_re]
    have hz : e * (wordProd u (List.ofFn p)).re ≤ 1 :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) he).trans
          ((Complex.abs_re_le_norm _).trans (wordProd_norm hu _)))
    linarith only [mul_le_mul_of_nonneg_left hz (wordCoefficient_nn hc h k p)]
  exact abs_le.mpr ⟨by linarith only [hh (-1) (by norm_num)],by simpa using hh 1 (by norm_num)⟩

def parity (f : I → ℤ) (i : I) : ℂ := if Even (f i) then 1 else -1

def boost (f : I → ℤ) (t : ℝ) (i : I) : ℂ := Real.exp (t * f i)

def flow (f : I → ℤ) (w : List I) := (w.map f).sum

omit [Fintype I] in
theorem parity_prod (f : I → ℤ) (w : List I) :
    wordProd (parity f) w = if Even (flow f w) then 1 else -1 := by
  induction w with
  | nil => simp [wordProd,flow]
  | cons i w ih =>
    change parity f i * wordProd (parity f) w = _
    rw [ih,parity,show flow f (i::w) = f i + flow f w from rfl]
    by_cases a : Even (f i) <;> by_cases b : Even (flow f w) <;> simp [Int.even_add,a,b]

omit [Fintype I] in
theorem boost_prod (f : I → ℤ) (t : ℝ) (w : List I) :
    (wordProd (boost f t) w).re = Real.exp (t * flow f w) := by
  suffices wordProd (boost f t) w = (Real.exp (t*flow f w) : ℂ) by rw [this,Complex.ofReal_re]
  induction w with
  | nil => simp [wordProd,flow]
  | cons i w ih =>
    change boost f t i * wordProd (boost f t) w = _
    rw [ih,boost,show flow f (i::w) = f i + flow f w from rfl,
      Int.cast_add,mul_add,Real.exp_add,Complex.ofReal_mul]

theorem even_cost (hc : 0 ≤ c) (h : TraceGood M) (f : I → ℤ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp t * (realZ c M (fun _ => 1) - realZ c M (parity f)) ≤
      2 * (realZ c M (boost f t) + realZ c M (boost f (-t))) := by
  apply hasSum_le _ (((realZ_sum c h _).sub (realZ_sum c h _)).mul_left _)
    (((realZ_sum c h _).add (realZ_sum c h _)).mul_left _)
  intro k
  rw [← sum_sub_distrib,← sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [parity_prod,wordProd_one,boost_prod,boost_prod,Complex.one_re]
  have hz := wordCoefficient_nn hc h k p
  split
  · rw [Complex.one_re,sub_self,mul_zero]; positivity
  rename_i hn
  rw [Complex.neg_re,Complex.one_re]
  let z := flow f (List.ofFn p)
  have h₁ : Real.exp t ≤ Real.exp (t*z) + Real.exp (-t*z) := by
    have hne : z ≠ 0 := by intro he; apply hn; change Even z; rw [he]; exact Even.zero
    rcases lt_or_gt_of_ne hne with h'|h'
    · have hx : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      exact (Real.exp_le_exp.mpr (by nlinarith : t ≤ -t*z)).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)
    have hx : 1 ≤ (z:ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
    exact (Real.exp_le_exp.mpr (by nlinarith : t ≤ t*z)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  unfold z at h₁
  linarith only [mul_le_mul_of_nonneg_left h₁ hz]

end Mix
end Half
