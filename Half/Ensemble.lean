module

public import Half.Trial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Elementary real thermal states and contractions. -/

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


variable {A B C : Mat I ℝ}

def Square (A : Mat I ℝ) : Prop := ∃ T : Mat I ℝ, A = T * Tᵀ
structure Density (A : Mat I ℝ) : Prop where
  pos : Square A
  norm : A.trace = 1

omit [DecidableEq I] in
theorem Square.symm (h : Square A) : A.IsSymm := by
  obtain ⟨T,rfl⟩ := h
  rw [IsSymm,transpose_mul,transpose_transpose]

omit [DecidableEq I] in
theorem Square.nn (h : Square A) (i : I) : 0 ≤ A i i := by
  obtain ⟨T,rfl⟩ := h
  simp only [Matrix.mul_apply,transpose_apply]
  exact sum_nonneg fun _ _ => mul_self_nonneg _

omit [DecidableEq I] in
theorem Square.entry (h : Square A) (i j : I) : |A i j| ≤ (A i i + A j j)/2 := by
  obtain ⟨T,rfl⟩ := h
  simp only [Matrix.mul_apply,transpose_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← sum_add_distrib,Finset.sum_div]
  refine sum_le_sum fun l _ => ?_
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (T i l - T j l),sq_nonneg (T i l + T j l)]

theorem Square.thermal (h : A.IsSymm) : Square (exp A) := by
  let C := (1/2:ℝ) • A
  have he : C.IsSymm := h.smul _
  refine ⟨exp C,?_⟩
  rw [he.exp.eq,← Matrix.exp_add_of_commute _ _ (Commute.refl _)]
  unfold C
  rw [← add_smul,show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul]

theorem exp_pos [Nonempty I] (h : A.IsSymm) : 0 < (exp A).trace := by
  have he := (exp_hermitian_strict (lift_symm h)).1
  simpa only [← complexify_exp,complexify_trace,Complex.ofReal_re] using! he

omit [DecidableEq I] in
theorem Square.scale (h : Square A) (hr : 0 ≤ r) : Square (r • A) := by
  obtain ⟨T,rfl⟩ := h
  refine ⟨Real.sqrt r • T,?_⟩
  rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Real.mul_self_sqrt hr]

def sandwich (F A : Mat I ℝ) := F * A * Fᵀ

omit [DecidableEq I] in
theorem Square.sand (h : Square A) (F : Mat I ℝ) : Square (sandwich F A) := by
  obtain ⟨T,rfl⟩ := h
  refine ⟨F*T,?_⟩
  simp only [sandwich,transpose_mul,Matrix.mul_assoc]

omit [DecidableEq I] in
theorem sand_tr (F A : Mat I ℝ) : (sandwich F A).trace = (A * (Fᵀ * F)).trace := by
  simp only [sandwich,Matrix.mul_assoc]
  rw [trace_mul_comm F,Matrix.mul_assoc]

def normalize (A : Mat I ℝ) := A.trace⁻¹ • A

omit [DecidableEq I] in
theorem density (h : Square A) (hp : 0 < A.trace) : Density (normalize A) := by
  refine ⟨h.scale (by positivity),?_⟩
  rw [normalize,trace_smul,smul_eq_mul,inv_mul_cancel₀ hp.ne']

def Small (F : Mat I ℝ) : Prop := ∀ T : Mat I ℝ, Square T → (T * (F*Fᵀ)).trace ≤ T.trace

omit [DecidableEq I] in
theorem Small.mul (h : Small A) (k : Small B) : Small (A*B) := by
  intro T ht
  have hh := k _ (ht.sand Aᵀ)
  rw [sandwich,transpose_transpose] at hh
  rw [transpose_mul]
  refine le_trans ?_ (h _ ht)
  rw [← trace_mul_cycle T A Aᵀ] at hh
  rw [← Matrix.mul_assoc]
  simpa only [Matrix.mul_assoc,trace_mul_comm Aᵀ] using hh

theorem small_d (w : I → ℝ) (h : ∀ i, w i ^ 2 ≤ 1) : Small (diagonal w) := by
  intro T ht
  rw [diagonal_transpose,diagonal_mul_diagonal]
  simp only [trace,diag_apply,mul_diagonal]
  refine sum_le_sum fun i _ => mul_le_of_le_one_right (ht.nn _) ?_
  exact (sq _).symm.le.trans (h i)

theorem small_orth (h : A*Aᵀ = 1) : Small A := by
  intro T _
  rw [h,mul_one]

end Polar
end Half
