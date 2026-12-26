module

public import Half.MeasuredFlow
public import Half.Quantile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A capped filter at each superlevel controls the full exponential moment. -/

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


variable {m : X → Bool} {g : Net E X} {V : State X → ℝ} {a : E → ℝ} {c : ℝ}

omit [Fintype X] [DecidableEq X] [Fintype E] in
theorem Lips.ramp (h : Lips g V a) (t : ℝ) : Lips g (Polar.ramp V t) a := by
  refine ⟨h.1, fun e i j hij => ?_⟩
  have hh := abs_le.mp (h.2 e i j hij)
  simp only [Polar.ramp,abs_le]
  rcases le_total 0 (V i - t) with hi | hi <;>
    rcases le_total 0 (V j - t) with hj | hj <;>
      simp only [min_eq_left, min_eq_right,hi,hj] <;> constructor <;> linarith

def Controlled (g : Net E X) (r : ℝ) (m : X → Bool) (V : State X → ℝ) (c : ℝ) :=
  ∀ {D : ℝ} {ρ : M X}, Available (exchange g) r D ρ →
    read ρ (mask m (diagonal V)) ≤ c + D

theorem soft_tail (hr : 0 ≤ r) (hl : Lips g V a) (hc : Controlled g r m V c)
    (t : ℝ) : t ≤ c + r * price a - 3/2 * Real.log (tilt g r m (ramp V t)) := by
  let f := ramp V t
  have hp : 0 < tilt g r m f := by
    rw [tilt]
    have hs := law_sum g r m
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (hs ▸ (by norm_num) :
      ∑ i, law g r m i ≠ 0)
    refine sum_pos' (fun i _ => mul_nonneg (law_nn ..) (Real.exp_pos _).le)
      ⟨i,mem_univ _,mul_pos (lt_of_le_of_ne (law_nn ..) hi.symm) (Real.exp_pos _)⟩
  let w := -Real.log (tilt g r m f)
  have he : Real.exp (-w) ≤ tilt g r m f := by rw [show -w = _ by exact neg_neg _,Real.exp_log hp]
  have hs := tilted_available hr (hl.ramp t) (fun i => min_le_left ..) he
  have ha := tilted_lower he
  have hb := (hs.reframe m).toDensity.ramp V 1 t
  simp only [one_mul,mask_read] at hb
  have hk := hc hs
  change t ≤ c + r * price a - 3/2 * Real.log (tilt g r m f)
  unfold w at *
  unfold f at *
  linarith

theorem mgf (hr : 0 ≤ r) (hl : Lips g V a) (hc : Controlled g r m V c) :
    ∑ i, law g r m i * Real.exp (V i / 3) ≤ 2 * Real.exp ((c + r * price a) / 3) := by
  let D := c + r * price a
  let W (i : State X) := Real.exp ((V i - D)/3)
  have hh (i : State X) : (∑ j with W i ≤ W j, law g r m j) * W i ^ 2 ≤ 1 := by
    let f := ramp V (V i)
    have hs : ∑ j with W i ≤ W j, law g r m j ≤ tilt g r m f := by
      rw [tilt]
      refine (sum_le_sum (g := fun j => law g r m j * Real.exp (2 * f j)) ?_).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
          (fun j _ _ => mul_nonneg (law_nn ..) (Real.exp_pos _).le))
      intro j hj
      have h := (mem_filter.mp hj).2
      simp only [W,Real.exp_le_exp] at h
      have hm : f j = 0 := min_eq_left (by linarith)
      simp [hm]
    apply le_trans (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
    by_cases hp : 0 < tilt g r m f
    · have ht := soft_tail hr hl hc (V i)
      rw [← Real.exp_log hp,show W i^2 = Real.exp (2*((V i-D)/3)) by simp [twice_exp,W,sq],
        ← Real.exp_add,Real.exp_le_one_iff]
      unfold D f
      linarith
    exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hp) (sq_nonneg _)).trans zero_le_one
  have hu := quantile (law g r m) W (law_nn g r m) (fun _ => (Real.exp_pos _).le) univ
    (fun i _ => hh i)
  rw [law_sum,Real.sqrt_one,mul_one] at hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro i _
  change _ ≤ law g r m i * W i * Real.exp (D/3)
  unfold W
  rw [mul_assoc,← Real.exp_add,show (V i-D)/3+D/3 = V i/3 by ring]

end Polar
end Half
