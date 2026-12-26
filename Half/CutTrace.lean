module

public import Half.PathSum
public import Half.Stationary
public import Half.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two cut currents as a diagonal insertion, and translation and exchange of coordinates. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

open scoped Matrix
open Cylinder

namespace Cut

variable {l m b g d h i j : ℕ}


def curr (w : Web n p k) (x : Coord n) (y : Coord p) := (flux (hRoll w x y) : ℝ)
def moment (c : ℝ) (n k : ℕ) (x y : Coord p) (i : Coord n) :=
  avg c n p k (fun w => curr w 0 x * curr w i y)

def swap (n p k : ℕ) : Web n p k ≃ Web p n k :=
  (swapEdge p n).symm.arrowCongr (Equiv.refl _)

theorem swap_avg (F : Web p n k → ℝ) :
    avg c n p k (fun a => F (swap n p k a)) = avg c p n k F := by
  rw [avg_def,avg_def,freeZ_swap,total,total]
  congr 1
  refine Fintype.sum_equiv (swap n p k) _ _ fun a => ?_
  have he : weight c (swap n p k a) = weight c a := by
    rw [weight,weight]
    congr 1
    · exact Equiv.prod_comp (swapEdge p n) (fun e => price c (a e))
    exact Fintype.prod_equiv (Equiv.prodComm _ _) _ _ fun ⟨x,y⟩ => site_swap ..
  rw [he]

theorem cut_limit (hc : 0 ≤ c) (x : Coord p) (i : Coord n) :
    Tendsto (fun k => moment c n k 0 x i) atTop (𝓝 (gamma c p n x i)) := by
  refine (gamma_clock hc x i).congr' (Eventually.of_forall fun k => ?_)
  unfold moment
  rw [← swap_avg]
  rfl

theorem at_origin (x y : Coord p) (i j : Coord n) (c : ℝ) (k : ℕ) :
    avg c n p k (fun w => curr w i x * curr w j y) = moment c n k 0 (y-x) (j-i) := by
  rw [moment,← average_shift i (fun w : Web n p k => curr w 0 0 * curr w (j-i) (y-x))]
  change _ = avg c n p k (fun w => curr w (i+0) 0 * curr w (i+(j-i)) (y-x))
  rw [add_zero,add_sub_cancel]
  let F (x y : Coord p) (a : Web p n k) :=
    (flux (vRoll a x i) : ℝ) * flux (vRoll a y j)
  change avg c n p k (fun w => F x y (swap n p k w)) =
    avg c n p k (fun w => F 0 (y-x) (swap n p k w))
  rw [swap_avg,swap_avg,← average_shift x (F 0 (y-x))]
  change _ = avg c p n k (F (x+0) (x+(y-x)))
  rw [add_zero,add_sub_cancel]

def probe (k : ℕ) (x : Coord p) : TM p k := diagonal fun v => (flux (v x):ℝ)
def current (x : Coord p) (w : List (Ribbon p k)) : ℝ :=
  flux ((w[0]?.getD (default : Ribbon p k)) x)

theorem first (x : Coord p) (c : ℝ) (k : ℕ) (l : ℕ) :
    sumPaths (1+l) c (current (k := k) x) =
    bare p k c * probe k x * bare p k c ^ l := by
  have he : sumPaths 1 c (current (k := k) x) = bare p k c * probe k x := by
    ext i j
    rw [sumPaths,Matrix.sum_apply,← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Ribbon p k)).symm,
      probe,Matrix.mul_diagonal]
    simp [current,path,List.ofFn_succ,pin,Matrix.smul_apply,smul_eq_mul,mul_ite,mul_comm]
  rw [← he,← all_paths]
  refine glue c fun u v hu _ => ?_
  simp [current,List.getElem?_append_left (by omega : 0 < u.length)]

theorem read (x : Coord p) (w : Web n p k) (hi : i < side n) :
    current x ((tape w).drop i) = curr w i x := by
  have hh : 0 < ((tape w).drop i).length := by simp only [List.length_drop,tape,List.length_ofFn]; omega
  unfold current
  rw [List.getElem?_eq_getElem hh,Option.getD_some]
  have he : ((tape w).drop i)[0] = hRoll w (i:Coord n) := by
    unfold tape at hh ⊢
    rw [List.getElem_drop,List.getElem_ofFn]; rfl
  rw [he]
  rfl

end Cut


end Clock
end Half
