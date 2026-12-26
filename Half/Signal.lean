module

public import Half.RealWeb
public import Half.MaskedLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Thermal probabilities in a local measurement basis, including across the twisted seam. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet

open Matrix NormedSpace Polar
open scoped Matrix

variable {n p k a m l : ℕ} {r : ℝ}


variable {X : Type} [Fintype X] [DecidableEq X]

def point {D : Type} [DecidableEq D] (i : D) := diagonal fun j => if j = i then (1:ℝ) else 0
def detector (m i : Bool) := selector m * point i * selector m

omit [DecidableEq X] in
theorem point_tensor (i : State X) : tensor (fun x => point (i x)) = point i := by
  ext u v
  rw [tensor,Matrix.of_apply]
  by_cases hu : u = v
  · subst u
    by_cases h : v = i
    · subst v; simp [point]
    obtain ⟨x,hx⟩ := Function.ne_iff.mp h
    rw [prod_eq_zero (mem_univ x) (by simp [point,hx])]
    simp [point,h]
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hu
  rw [prod_eq_zero (mem_univ x) (by simp [point,hx])]
  simp [point,hu]

theorem detector_tensor (m i : State X) :
    tensor (fun x => detector (m x) (i x)) = mask m (point i) := by
  rw [mask,into_def,← point_tensor, basisChange,tensor_mul,tensor_mul]
  rfl

theorem diagonal_read (m i : State X) (K : M X) :
    (exp (r • K) * tensor (fun x => detector (m x) (i x))).trace =
      exp (r • mask m K) i i := by
  rw [detector_tensor,← mask_trace m,map_mul,undo,mask_exp,map_smul]
  simp [point,trace,mul_diagonal]

theorem detected (r : ℝ) (d : Bool) (m i : State (Rect n p)) :
    physical r d (fun x => detector (m x) (i x)) =
      exp (r • mask m (seamGen n p d)) i i := diagonal_read ..

theorem seam_symm (n p : ℕ) (d : Bool) : (seamGen n p d).IsSymm := by
  rw [IsSymm,seamGen,transpose_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [twistedBond,transpose_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [transpose_mul,transpose_smul,s_tr,s_tr,Matrix.smul_mul,Matrix.mul_smul]
  congr 1
  exact slot_comm (grid_noloop n p e).symm _ _

theorem positive (r : ℝ) (d : Bool) (m i : State (Rect n p)) :
    0 ≤ physical r d (fun x => detector (m x) (i x)) := by
  rw [detected]
  have hs : (mask m (seamGen n p d)).IsSymm := by rw [IsSymm,mask_transpose,seam_symm n p d]
  exact (Square.thermal (hs.smul r)).nn i

theorem total (r : ℝ) (d : Bool) (m : State (Rect n p)) :
    ∑ i : State (Rect n p), physical r d (fun x => detector (m x) (i x)) =
      boxZ 0 (2*r) n p (angle d) 0 := by
  simp only [detected,← map_smul,← mask_exp]
  exact (mask_trace m _).trans (seam_trace r n p d)

theorem physical_law (r : ℝ) (m i : State (Rect n p)) :
    physical r false (fun x => detector (m x) (i x)) =
      law (gridNet n p) r m i * freeZ 0 (2*r) n p := by
  have he := total r false m
  simp only [detected,ordinary] at he ⊢
  unfold law
  change _ = _ / _ * boxZ 0 (2*r) n p (angle false) 0
  have hn := boxZ_pos 0 (2*r) n p (angle false) 0
  change (exp (r • mask m (exchange (gridNet n p)))).trace = _ at he
  rw [he,div_mul_cancel₀ _ hn.ne']

end Sheet
end Half
