module

public import Half.LowerBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! A trace bound for a strip with blank outer quarters. No dependence on matrix dimension. -/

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


theorem close (hx : Small x) (hx' : 0 ≤ x) :
    Real.exp (10^10*x^2) ≤ 3/2 := by
  have hh : 10^10*x^2 ≤ 1/4 := by
    unfold Small at hx
    linarith only [pow_le_pow_left₀ hx' hx 2]
  refine (Real.exp_le_exp.mpr hh).trans ?_
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

theorem schatten (hp : Profile T L Q) (ht : Taylor A T L Q x)
    (hx : 0 < x) (hs : Small x) (h : Polar.Square D)
    (ha : ∀ u, size (Aᵀ *ᵥ u) ≤ (3/2:ℝ)^2 * read u D u) (n : ℕ) :
    moment A (2*n) ≤ 40 * Real.exp (10^11*x^2)^(4*n) * (T^(4*n)).trace +
      (3/4:ℝ)^n * (D^n).trace := by
  let f := leftFrame A
  let G := T^(4*n)
  have hg := square_pow hp.start (4*n)
  let E := Real.exp (10^11*x^2)^(4*n)
  have he : 0 ≤ E := by unfold E; positivity
  have hu (i) : f.eig i ^ (2*n) ≤ E *
      (4*read (f.vec i) G (f.vec i) + 16*read (f.vec i) (A*G*Aᵀ) (f.vec i)) +
        (3/4:ℝ)^n * read (f.vec i) (D^n) (f.vec i) := by
    have hi := f.eval 1 i
    rw [pow_one,pow_one] at hi
    rw [← hi,← length]
    rcases le_total (size (Aᵀ *ᵥ f.vec i)) (1/4) with hh|hh
    · refine (lower h (ha _) (f.unit _) hh _).trans (le_add_of_nonneg_left ?_)
      exact mul_nonneg he (add_nonneg (mul_nonneg (by norm_num) (square_nn hg _))
        (mul_nonneg (by norm_num) (square_nn (hg.sand A) _)))
    have hv := above hp ht hx hs (f.unit _) hh (2*n)
    rw [show 2*(2*n) = 4*n by omega] at hv
    exact hv.trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (square_nn (square_pow h n) _)))
  have hi := sum_le_sum (s := univ) fun i _ => hu i
  rw [moment,f.tr]
  refine hi.trans ?_
  simp only [sum_add_distrib,← Finset.mul_sum,basis_sum]
  have hh := weighted ((hp.first ht hx hs).mono (close hs hx.le)) (by norm_num) hg
  change E * (4 * G.trace + 16 * (A*G*Aᵀ).trace) + _ ≤ 40 * E * G.trace + _
  linarith only [mul_le_mul_of_nonneg_left hh he]

end Form
end Half
