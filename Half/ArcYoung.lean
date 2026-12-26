module

public import Half.ArcCoins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An exponential comparison uniform in the word and in the number of imaginary-time slices. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Arcs

open Matrix

variable {Ω Λ X : Type} [Fintype X] [DecidableEq X]


open Real

def share (t : ℝ) := 2 * (1 - cos (t/2))

theorem exponential_quarter : exp (-(1/2:ℝ)) ≤ cos (π/2/2) := by
  rw [show π/2/2 = π/4 by ring,cos_pi_div_four,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := Real.add_one_le_exp (1/2)
  have hs : 4/3 ≤ √2 := by nlinarith [Real.sqrt_nonneg (2:ℝ),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith

variable {t : ℝ} {f : ℝ → ℂ}

theorem selected (ht : 1/2 ≤ cos (t/2)) (u : ℝ) (j : ℕ) :
    exp (share t*u) * cos (t/2)^j ≤
      (1-share t) + share t * exp u * cos (π/2/2)^j := by
  have h : 0 ≤ share t := mul_nonneg (by norm_num) (sub_nonneg.mpr (cos_le_one _))
  have h' : 0 ≤ 1 - share t := by unfold share; linarith
  have h₁ : cos (t/2) ≤ exp (share t * (-(1/2))) := by
    apply le_trans _ (add_one_le_exp _)
    unfold share; linarith
  have h₂ := convexOn_exp.2 (x := 0) (y := u + j * (-(1/2))) (Set.mem_univ _)
    (Set.mem_univ _) h' h (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at h₂
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h₁ j) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_add,show share t*u+j*(share t*(-(1/2))) =
    share t*(u+j*(-(1/2))) by ring]
  apply h₂.trans
  rw [exp_add,exp_nat_mul,← mul_assoc (share t)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_pos _).le exponential_quarter j) (by positivity))

theorem Coins.young (h : Coins f) (ht : 1/2 ≤ cos (t/2)) (u : ℝ) :
    exp (share t*u) * (f t).re ≤
      (1-share t)*(f 0).re + share t * exp u * (f (π/2)).re := by
  induction h with
  | @atom r hr j =>
    simp only [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re,zero_div,cos_zero,
      one_pow,mul_one]
    linarith only [mul_le_mul_of_nonneg_left (selected ht u j) hr]
  | add _ _ i j =>
    simp only [Complex.add_re]
    linarith only [i,j]

def approx (n p : ℕ) (c t : ℝ) (k : ℕ) :=
  (((1 + dt k • generator n p c t)^k).trace *
      Fintype.card (Spins 0 (Rect n p))).re

def factor (n p : ℕ) (c : ℝ) := exp (c * Fintype.card (Edge n p)) *
    Fintype.card (Spins 0 (Rect n p))

open scoped Matrix.Norms.Operator in
theorem approx_limit (n p : ℕ) (c t : ℝ) :
    Tendsto (approx n p c t) atTop (𝓝 (factor n p c * boxZ 0 c n p t 0)) := by
  let A := generator n p c t
  have hd : HasDerivAt (fun x : ℝ => 1 + x • A) A 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const A).const_add 1
  have h := (continuous_id.matrix_trace.tendsto _).comp (product_limit hd (by simp))
  have he := (Complex.continuous_re.continuousAt.tendsto.comp h).mul_const
    (Fintype.card (Spins 0 (Rect n p)) : ℝ)
  simp only [Function.comp_def,id_eq,A] at he
  rw [factor,mul_right_comm,← identify]
  unfold approx
  simpa only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,mul_zero,sub_zero] using! he

end Arcs
end Half
