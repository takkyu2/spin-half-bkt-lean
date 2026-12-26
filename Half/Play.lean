module

public import Half.Ensemble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The pressure bound for a family of Kraus operators. The only information cost is the log of its size. -/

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


variable {A B F ρ K : Mat I ℝ} {D : ℝ}

def read (ρ A : Mat I ℝ) := (ρ*A).trace

def gain (T L : E → Mat I ℝ) := ∑ e, (T e)ᵀ * L e * T e

def Play (K : Mat I ℝ) (r : ℝ) (T L : E → Mat I ℝ) : Prop :=
  (∑ e, (T e)ᵀ * T e) = 1 ∧ (∀ e, Small (T e)) ∧ (∀ e, (L e).IsSymm) ∧
    ∀ e, (exp (r • L e)).trace ≤ (exp (r • K)).trace

structure Available (K : Mat I ℝ) (r D : ℝ) (ρ : Mat I ℝ) : Prop extends Density ρ where
  le : ∀ {U : Type} [Fintype U] [Nonempty U] {T L : U → Mat I ℝ}, Play K r T L →
    r * (read ρ (gain T L) - read ρ K) ≤ D + Real.log (Fintype.card U)

def penalty (K F : Mat I ℝ) (r : ℝ) :=
  read (exp (r • K)) (Fᵀ*F*K) - read (sandwich F (exp (r • K))) K

omit [DecidableEq I] in
theorem read_sand (F ρ A : Mat I ℝ) :
    read (sandwich F ρ) A = read ρ (Fᵀ*A*F) := by
  rw [read,read,sandwich]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm F]
  simp only [Matrix.mul_assoc]

omit [DecidableEq I] in
theorem read_norm (ρ A : Mat I ℝ) :
    read (normalize ρ) A = read ρ A / ρ.trace := by
  rw [read,read,normalize,Matrix.smul_mul,trace_smul,smul_eq_mul,div_eq_inv_mul]

theorem totalized (h : K.IsSymm) (V L : E → Mat I ℝ) (hv : ∀ e, Small (V e))
    (hl : ∀ e, (L e).IsSymm) (hz : ∀ e, (exp (r • L e)).trace ≤ (exp (r • K)).trace)
    (t : ℝ) :
    r * (read (exp (r • K)) (gain V L) - read (exp (r • K)) ((∑ e, (V e)ᵀ * V e) * K)) +
      (1+t) * read (exp (r • K)) (∑ e, (V e)ᵀ * V e) ≤
        Fintype.card E * (Real.exp t * (exp (r • K)).trace) := by
  have he (e) := (shifted (h.smul r) ((hl e).smul r) (V e) t).trans
    (mul_le_mul_of_nonneg_left ((hv e _ (Square.thermal ((hl e).smul r))).trans (hz e))
      (Real.exp_pos t).le)
  have hs := sum_le_sum (s := univ) fun e _ => he e
  simp only [sum_const,card_univ,nsmul_eq_mul,Matrix.mul_smul,Matrix.smul_mul,
    mul_sub,trace_sub,trace_smul,smul_eq_mul,← Finset.mul_sum,← trace_sum,
    sum_add_distrib,sum_sub_distrib,← Finset.sum_mul] at hs
  simp only [read,gain,Finset.sum_mul,Finset.mul_sum,trace_sum,mul_sub,
    ← sum_add_distrib,← sum_sub_distrib] at hs ⊢
  exact hs

end Polar
end Half
