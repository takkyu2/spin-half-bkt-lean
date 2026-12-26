module

public import Half.Gradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Large coefficients can be removed by boundedness before applying the soft tail estimate. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY hiding step

namespace Polar

open Matrix NormedSpace
open scoped Matrix

variable {X Y E I : Type} [Fintype X] [DecidableEq X] [Fintype Y]
  [Fintype E] [Fintype I] [DecidableEq I] {n p : ℕ} {b r : ℝ}

variable {U : Type} [Fintype U]

open Modes

variable [NeZero n] {T : Mesh X} {j : G n ↪ X} {ρ : M X} {K : ℕ}

variable {a m l : ℕ} [NeZero a] [NeZero m] [NeZero l] [NeZero p]

variable {J : U → G n ↪ X} {D : ℝ}

variable {P : Mesh U} {M₀ : X → Bool}


def retain (n : ℕ) (t : ℝ) := if |3*t| ≤ (n:ℝ)^2 / 8 then 3*t else 0

theorem retain_abs (n : ℕ) (t : ℝ) : |retain n t| ≤ (n:ℝ)^2/8 := by
  unfold retain
  split
  · assumption
  rw [abs_zero]; positivity

theorem retain_cost (n : ℕ) (t : ℝ) : retain n t ^2 ≤ 9*t^2 := by
  unfold retain
  split
  · exact le_of_eq (by ring)
  norm_num; positivity

theorem large (hr : 0 < r) (hn : Sized r n) (t x : ℝ) (hx : |x| ≤ 2) :
    t*x ≤ retain n t * x/3 + (10^20/r) * t^2 := by
  unfold retain
  split
  · linarith only [show 0 ≤ (10^20/r) * t^2 by positivity]
  rename_i he
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)] at he
  have hu : (1:ℝ) ≤ n := by exact_mod_cast (NeZero.one_le : 1 ≤ n)
  have ht : 2*r ≤ 10^20 * |t| := by nlinarith [hn.2.2]
  rw [zero_mul,zero_div,zero_add,div_mul_eq_mul_div,le_div_iff₀ hr]
  have hh := mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    ((abs_mul t x).le.trans (mul_le_mul_of_nonneg_left hx (abs_nonneg _)))) hr.le
  have hz := mul_le_mul_of_nonneg_right ht (abs_nonneg t)
  rw [mul_assoc (10^20:ℝ),← sq,sq_abs] at hz
  linarith only [hh,hz]

theorem gradient (h : Layout T P J) (hm : ∀ u, Balanced M₀ (J u))
    (hf : Four (links T)) (hk : Dom (links T) r) (hr : 0 < r) (hn : Sized r n)
    (b c : Bool) (q : U → ℝ) :
    ∑ i, law (links T) r M₀ i * Real.exp (dipole P J M₀ b c q i) ≤
      2 * Real.exp ((10^21/r) * ∑ u, q u^2) := by
  let w (u) := retain n (q u)
  let F := (10^20/r) * ∑ u, q u^2
  have he (i : State X) :
      dipole P J M₀ b c q i ≤ dipole P J M₀ b c w i / 3 + F := by
    unfold dipole F
    rw [Finset.sum_div,Finset.mul_sum,← sum_add_distrib]
    refine sum_le_sum fun u _ => large hr hn (q u) _ ?_
    exact (abs_sub ..).trans (by linarith only [component_bound M₀ (J u) c i, component_bound M₀ (J (P b u)) c i])
  have ht := grad_small h hm hf hk hr hn b c (q := w) (fun u => retain_abs n (q u))
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right ht (Real.exp_pos F).le) ?_)
  · rw [Finset.sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (he i)) (law_nn ..)
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  have hh := sum_le_sum (s := univ) fun u _ => retain_cost n (q u)
  rw [← Finset.mul_sum] at hh
  unfold w F
  simp only [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hr.le)]

end Polar
end Half
