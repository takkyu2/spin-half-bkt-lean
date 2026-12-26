module

public import Half.RealMatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Expectation of a product insertion as a signed finite tensor contraction. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet

open Matrix NormedSpace Polar
open scoped Matrix

variable {n p k a m l : ℕ} {r : ℝ}


open Clock (Web)

def rotate (d : Bool) (u : Cable k) := fun i => change d (u i)
def charge (d : Bool) (u : Cable k) :=
  ∏ i, match u i with
  | none => (1:ℝ)
  | some b => phase d b

def factor (w e s t : Cable k) (A : Q) :=
  ((List.ofFn fun i => gate (w i) (e i) (s i) (t i)).prod * A).trace

def raw (d : Bool) (a : Web n p k) (x : Rect n p) (A : Q) :=
  factor (a ((x.1-1,x.2),false)) (rotate (d && lastCoord x.1) (a (x,false)))
    (a ((x.1,x.2-1),true)) (a (x,true)) A

def paid (r : ℝ) (d : Bool) (a : Web n p k) :=
  ∏ e, Clock.price r (a e) * charge (d && seamX e) (a e)

def approx (r : ℝ) (d : Bool) (A : Rect n p → Q) (k : ℕ) :=
  ∑ a : Web n p k, paid r d a * ∏ x, raw d a x (A x)

theorem evaluate (r : ℝ) (d : Bool) (A : Rect n p → Q) (k : ℕ) :
    (gas (rate r d) (matching d) (dt k) ^ k * tensor A).trace = approx r d A k := by
  rw [gas,ordered_pow,Finset.sum_mul,trace_sum]
  refine Fintype.sum_equiv (rearrange (Fin k) (Edge n p) Color) _ _ fun a => ?_
  rw [list_weight (matching d) (fun v => ∏ e, tickWeight (rate r d) e (v e) (dt k)),
    Matrix.smul_mul,trace_smul,smul_eq_mul,List.map_ofFn,List.map_ofFn,List.prod_ofFn]
  simp only [Function.comp_def,matching]
  rw [product_tensor (fun i => gates d (a i)),tensor_mul,tensor_trace]
  congr 1
  rw [Finset.prod_comm]
  refine prod_congr rfl fun e _ => ?_
  rw [Clock.price,charge,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  change tickWeight _ _ (a i e) _ = Clock.cost r k (a i e) *
    (match a i e with | none => (1:ℝ) | some b => phase (d && seamX e) b)
  cases a i e <;> simp [Clock.cost,tickWeight,rate,mul_assoc]

def physical (r : ℝ) (d : Bool) (A : Rect n p → Q) :=
  (exp (r • seamGen n p d) * tensor A).trace

open scoped Matrix.Norms.Operator in
theorem physical_limit (r : ℝ) (d : Bool) (A : Rect n p → Q) :
    Tendsto (approx r d A) atTop (𝓝 (physical r d A)) := by
  have h : Continuous (fun X : M (Rect n p) => (X * tensor A).trace) :=
    (continuous_id.mul continuous_const).matrix_trace
  simpa only [Function.comp_def,evaluate] using! (h.tendsto _).comp (evolve r n p d)

end Sheet
end Half
