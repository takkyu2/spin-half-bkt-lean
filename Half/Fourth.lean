module

public import Half.Strip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform norm control of finite sums and two successive strip comparisons. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

open Matrix NormedSpace
open scoped Matrix

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I]

omit [DecidableEq D] in
theorem re_trace_hs (A B : Mat D ℂ) :
    (A * Bᴴ).trace.re ^ 2 ≤ hs A * hs B := by
  have h := trace_cs A Bᴴ
  rw [hs_star] at h
  exact (sq_le_sq.mpr ((Complex.abs_re_le_norm _).trans (le_abs_self _))).trans h

omit [DecidableEq D] in
theorem bound_sum {T : I → Mat D ℂ} {a : I → ℝ} (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i, HBound (T i) (a i)) : HBound (∑ i, T i) (∑ i, a i) := by
  intro B
  have hp := hs_nn B
  rw [Finset.sum_mul,hs_trace,conjTranspose_sum,sq]
  simp only [Finset.sum_mul,Finset.mul_sum,trace_sum,Complex.re_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have hh := re_trace_hs (T j * B) (T i * B)
  have hq := mul_le_mul (h j B) (h i B) (hs_nn _) (mul_nonneg (sq_nonneg _) hp)
  have := ha i
  have := ha j
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  exact (hh.trans hq).trans_eq (by ring)

theorem bound_letter {T : Mat D ℂ} (h : Tᴴ*T = 1) (a : ℝ) :
    HBound ((a:ℂ) • T) |a| := by
  intro B
  have he : hs (T*B) = hs B := by
    rw [hs_trace,hs_trace,conjTranspose_mul,← Matrix.mul_assoc,trace_mul_cycle,
      ← Matrix.mul_assoc,h,one_mul]
  rw [Matrix.smul_mul,← he]
  simp only [hs,Matrix.smul_apply,smul_eq_mul,norm_mul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,Finset.mul_sum]
  exact le_rfl

theorem bound_four {A F : Mat D ℂ} {R : ℝ} (h : A.IsHermitian) (hf : Fᴴ = F)
    (hb : HBound F R) :
    (exp A * ((F*F)*(F*F))).trace.re ≤ R^2 * (exp A * (F*F)).trace.re := by
  obtain ⟨B,hb',he⟩ := half_heat h
  have ht := hs_right (A := F) (show HBound Fᴴ R by rwa [hf]) (B*F)
  rw [hs_trace,hs_trace,conjTranspose_mul,conjTranspose_mul,hb'.eq,hf] at ht
  rw [he]
  simp only [Matrix.mul_assoc] at ht ⊢
  rw [trace_mul_comm B,trace_mul_comm B (B*(F*F))]
  simpa only [Matrix.mul_assoc] using ht

namespace Test

variable (F : Test I) {n s r : ℕ} {c : ℝ}

theorem value_bound (n p : ℕ) : HBound (F.value n p) (∑ i, |F.coef i|) := by
  apply bound_sum (fun _ => abs_nonneg _)
  intro i
  apply bound_letter
  rw [mat,xword_star,xword_twice]

theorem fourth_bound (c : ℝ) (n p : ℕ) (ha : ∑ i, |F.coef i| ≤ 2) :
    F.sqr.sqr.mean c n p ≤ 4 * F.sqr.mean c n p := by
  have hb := (F.value_bound n p).mono (sum_nonneg fun _ _ => abs_nonneg _) ha
  have ht := bound_four (boxGen_star 0 c n p) (F.star_value n p) hb
  rw [show (2:ℝ)^2 = 4 by norm_num] at ht
  rw [mean,mean,← mul_div_assoc,value_sqr,value_sqr]
  exact div_le_div_of_nonneg_right ht (freeZ_pos ..).le

omit [Fintype I] in
theorem sqr_trans : F.sqr.trans = F.trans.sqr := by
  simp [sqr,trans,turnWord]

theorem two_strips (hc : 0 ≤ c) (hr : side s = 2*r) (h₀ : side s ≤ side n)
    (hn : side n ≤ 4*side s) (h : F.within r) (h' : F.trans.within r)
    (ha : ∑ i, |F.coef i| ≤ 2) :
    (F.mean c n n ^ 2)^2 ≤ areaCost c ^ 21 * (4 * F.sqr.mean c s s) := by
  have h₁ := F.strip_bound hc hr h₀ hn hn h
  have h₂ := F.trans.sqr.strip_bound hc hr h₀ hn (by omega : side s ≤ 4*side s)
    (F.trans.sqr_fits h')
  have h₃ := F.fourth_bound c s s ha
  rw [F.sqr.mean_trans,F.sqr_trans] at h₁
  rw [F.sqr.sqr.mean_trans,F.sqr.sqr_trans,F.sqr_trans] at h₃
  have hp := area_pos c
  refine (pow_le_pow_left₀ (sq_nonneg _) h₁ 2).trans ?_
  rw [mul_pow,show 21 = 7*2+7 by decide,pow_add,pow_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact h₂.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))

end Test
end Half
