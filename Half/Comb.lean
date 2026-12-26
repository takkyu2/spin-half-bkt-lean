module

public import Half.PathSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Evenly separated cuts within a band and the self-adjoint transfer of a real tilt. -/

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


def raw (h : ℕ) (w : List (Ribbon p k)) (y : Coord p) : ℤ :=
  ∑ i ∈ range h, flux ((w[2*i]?.getD default) y)

def sample (b h : ℕ) (a : Web n p k) (y : Coord p) : ℝ :=
  ∑ i ∈ range h, (flux (hRoll a (↑(b+2*i:ℕ)) y) : ℝ)

theorem read_clip (hb : b+2*h ≤ side n) (a : Web n p k) (y : Coord p) :
    (raw h (clip b (2*h) (tape a)) y : ℝ) = sample b h a y := by
  rw [raw,Int.cast_sum,sample]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hh : 2*i < (clip b (2*h) (tape a)).length := by
    simp only [clip,tape,List.length_take,List.length_drop,List.length_ofFn]; omega
  rw [List.getElem?_eq_getElem hh,Option.getD_some]
  have hh' : (clip b (2*h) (tape a))[2*i] = hRoll a (↑(b+2*i:ℕ)) := by
    unfold clip tape at hh ⊢; rw [List.getElem_take,List.getElem_drop,List.getElem_ofFn]; rfl
  rw [hh']

theorem raw_add {u v : List (Ribbon p k)} (hu : u.length = 2*l) (_hv : v.length = 2*m)
    (y : Coord p) : raw (l+m) (u++v) y = raw l u y + raw m v y := by
  rw [raw,raw,raw,sum_range_add]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [List.getElem?_append_left (by omega : 2*i < u.length)]
  refine sum_congr rfl fun i hi => ?_
  rw [List.getElem?_append_right (by omega : u.length ≤ 2*(l+i)),
    show 2*(l+i)-u.length = 2*i by omega]

def payout (h : ℕ) (t : Coord p → ℝ) (w : List (Ribbon p k)) :=
  Real.exp (∑ y, t y * raw h w y)

def charged (k : ℕ) (c : ℝ) (h : ℕ) (t : Coord p → ℝ) : TM p k :=
  sumPaths (2*h) c (payout h t)

theorem charged_add (k : ℕ) (c : ℝ) (l m : ℕ) (t : Coord p → ℝ) :
    charged k c (l+m) t = charged k c l t * charged k c m t := by
  rw [charged,charged,charged,Nat.mul_add]
  refine glue c fun u v hu hv => ?_
  simp only [payout,raw_add hu hv,Int.cast_add,mul_add,sum_add_distrib,Real.exp_add]

theorem charged_one (k : ℕ) (c : ℝ) (t : Coord p → ℝ) :
    charged k c 1 t = bare p k c * diagonal
      (fun v : Ribbon p k => Real.exp (∑ y, t y * flux (v y))) * bare p k c := by
  rw [charged,show 2*1 = 1+1 by decide]
  let F (u : List (Ribbon p k)) := Real.exp (∑ y : Coord p, t y * flux ((u[0]?.getD (default : Ribbon p k)) y))
  have he : sumPaths 1 c F = bare p k c * diagonal
      (fun v : Ribbon p k => Real.exp (∑ y, t y * flux (v y))) := by
    ext i j
    rw [sumPaths,Matrix.sum_apply,← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Ribbon p k)).symm,
      Matrix.mul_diagonal]
    simp [F,path,List.ofFn_succ,pin,Matrix.smul_apply,smul_eq_mul,mul_ite,mul_comm]
  rw [← he,← pow_one (bare p k c),← all_paths]
  refine glue c fun u v hu _ => ?_
  simp [payout,F,raw,List.getElem?_append_left (by omega : 0 < u.length)]

theorem charged_symm (k : ℕ) (c : ℝ) (h : ℕ) (t : Coord p → ℝ) :
    (charged k c h t).IsSymm := by
  have he : charged k c h t = (charged k c 1 t)^h := by
    induction h with
    | zero => simp [charged,sumPaths,payout,raw,path]
    | succ h ih => rw [charged_add,ih,pow_succ]
  rw [he]
  apply IsSymm.pow
  rw [IsSymm,charged_one,transpose_mul,transpose_mul,diagonal_transpose,(bare_symm ..).eq,
    Matrix.mul_assoc]

end Cut


end Clock
end Half
