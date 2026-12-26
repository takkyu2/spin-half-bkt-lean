module

public import Half.Spool
public import Half.Letter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact spatial transfer at each clock depth. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet

open Matrix NormedSpace Polar
open scoped Matrix

variable {n p k a m l : ℕ} {r : ℝ}

open Clock (Ribbon TM Web price bill hRoll vRoll)


def mark (k : ℕ) (r : ℝ) (d : Bool) (A : Rect n p → Q) (x : Coord n) :=
  col k r (fun y => A (x,y)) * hol p k (d && lastCoord x)

theorem attach (k : ℕ) (r : ℝ) (d : Bool) (A : Rect n p → Q) :
    chain (mark k r d A) =
      chain (fun x => col k r (fun y => A (x,y))) * hol p k d := by
  rw [← chain_last]
  congr 1
  funext x
  by_cases h : x.val+1 = side n <;> simp only [mark,lastCoord,h,decide_true,decide_false,Bool.and_true,Bool.and_false,
    hol_zero,mul_one,↓reduceIte]

theorem paid_eq (r : ℝ) (d : Bool) (a : Web n p k) :
    paid r d a = (∏ x, bill r (hRoll a x)) * (∏ x, bill r (vRoll a x)) *
      ∏ x, fee (d && lastCoord x) (hRoll a x) := by
  have hh (v : Cable k) : charge false v = 1 := by
    refine prod_eq_one fun i _ => ?_
    cases v i <;> rfl
  rw [paid,prod_mul_distrib,Fintype.prod_prod_type_right,Fintype.prod_bool,mul_comm
    (∏ z : Rect n p, price r (a (z,true))),Fintype.prod_prod_type_right
    (f := fun e : Edge n p => charge (d && seamX e) (a e)),Fintype.prod_bool]
  simp [seamX,hh,Fintype.prod_prod_type,fee,bill,hRoll,vRoll]

theorem distribute (hr : 0 ≤ r) (d : Bool) (A : Rect n p → Q) (a : Web n p k) :
    paid r d a * ∏ z, raw d a z (A z) =
      ∏ x, unit r (fun y => A (x,y)) (hRoll a (x-1))
        (R p k (d && lastCoord x) (hRoll a x)) (vRoll a x) *
          fee (d && lastCoord x) (hRoll a x) := by
  simp only [unit,R_bill,prod_mul_distrib]
  have he : ∏ x, Real.sqrt (bill r (hRoll a (x-1))) =
      ∏ x, Real.sqrt (bill r (hRoll a x)) :=
    Equiv.prod_comp (Equiv.subRight 1) (fun x => Real.sqrt (bill r (hRoll a x)))
  rw [he,← prod_mul_distrib]
  simp_rw [Real.mul_self_sqrt (Clock.bill_nn hr _)]
  rw [paid_eq,Fintype.prod_prod_type,mul_right_comm]
  rfl

theorem cable (hr : 0 ≤ r) (d : Bool) (A : Rect n p → Q) (k : ℕ) :
    (chain (fun x => col k r (fun y => A (x,y))) * hol p k d).trace = approx r d A k := by
  rw [← attach,chain_trace,approx,← Equiv.sum_comp (Clock.rollEquiv n p k).symm,
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  simp only [mark,hol_col,col,Matrix.of_apply,Finset.sum_mul]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun v _ => (distribute hr d A ((Clock.rollEquiv n p k).symm (u,v))).symm

def bare (p k : ℕ) (r : ℝ) : TM p k := col k r (fun _ => 1)

theorem bare_symm (p k : ℕ) (r : ℝ) : (bare p k r).IsSymm := col_tr ..

theorem total_limit (hr : 0 ≤ r) (n p : ℕ) (d : Bool) :
    Tendsto (fun k => (bare p k r ^ side n * hol p k d).trace) atTop
      (𝓝 (boxZ 0 (2*r) n p (angle d) 0)) := by
  have h := physical_limit r d (fun _ : Rect n p => 1)
  simp only [physical,tensor_one,mul_one,Polar.seam_trace] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  rw [← cable hr,plain]
  rfl

end Sheet
end Half
