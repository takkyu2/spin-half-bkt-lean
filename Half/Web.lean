module

public import Half.Dimer
public import QXY.Flow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An exact finite directed-current sum converging to the quantum partition function. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

abbrev Web (n p k : ℕ) := Edge n p → Ink k

def spool (w e s t : Ink k) := (List.ofFn fun i => gate (w i) (e i) (s i) (t i)).prod

def site (w e s t : Ink k) := (spool w e s t).trace.re

theorem spool_nn (w e s t : Ink k) : RealNN (spool w e s t).trace := by
  have h := good_of_entries (F := fun i => gate (w i) (e i) (s i) (t i))
    (fun i j l => gate_nn ..) (List.ofFn (id : Fin k → Fin k))
  simpa only [List.map_ofFn,Function.comp_id,spool] using h

theorem site_complex (w e s t : Ink k) : (site w e s t : ℂ) = (spool w e s t).trace := by
  exact Complex.ext rfl (spool_nn w e s t).im.symm

def invert (a : Ink k) : Ink k := fun i => turn (a i)

@[simp] theorem invert_invert (a : Ink k) : invert (invert a) = a := by
  funext i
  simp only [invert,turn,Option.map_map]
  cases a i <;> simp

theorem site_symm (w e s t : Ink k) : site w e s t = site e w (invert s) (invert t) := by
  have h := congrArg Complex.re (Mirror.trace (Mirror.product (a := fun i => gate (w i) (e i) (s i) (t i))
    (b := fun i => gate (e i) (w i) (turn (s i)) (turn (t i))) fun i => gate_mirror _ _ _ _))
  simpa only [Complex.conj_re] using! h

theorem site_swap (w e s t : Ink k) : site w e s t = site s t w e := by
  unfold site spool
  simp_rw [gate_swap (w _) (e _)]

def vertex (a : Web n p k) (x : Rect n p) :=
  site (a ((x.1-1,x.2),false)) (a (x,false)) (a ((x.1,x.2-1),true)) (a (x,true))

def cost (c : ℝ) (k : ℕ) (m : Mark) : ℝ := if m.isSome then dt k * c else 1

def price (c : ℝ) (s : Ink k) := ∏ i, cost c k (s i)

def weight (c : ℝ) (a : Web n p k) := (∏ e, price c (a e)) * ∏ x, vertex a x

theorem price_nn (hc : 0 ≤ c) (s : Ink k) : 0 ≤ price c s := by
  apply prod_nonneg
  intro i _
  unfold cost dt
  split <;> positivity

theorem weight_nn (hc : 0 ≤ c) (a : Web n p k) : 0 ≤ weight c a :=
  mul_nonneg (prod_nonneg fun _ _ => price_nn hc _)
    (prod_nonneg fun _ _ => (spool_nn ..).re)

def stamp (u : Bool → ℂ) : Mark → ℂ
  | none => 1
  | some b => u b

def marked (u : Tags (Edge n p)) (a : Web n p k) :=
  ∏ e, ∏ i, stamp (fun b => u (e,b)) (a e i)

theorem evaluation (c : ℝ) (u : Tags (Edge n p)) (k : ℕ) :
    (gas (rate c u) matching (dt k) ^ k).trace =
    ∑ a : Web n p k, (weight c a : ℂ) * marked u a := by
  rw [gas,ordered_pow,trace_sum]
  refine Fintype.sum_equiv (rearrange (Fin k) (Edge n p) Mark) _ _ fun a => ?_
  rw [list_weight matching (fun v => ∏ e, tickWeight (rate c u) e (v e) (dt k)),
    trace_smul,smul_eq_mul,List.map_ofFn,List.map_ofFn,List.prod_ofFn]
  simp only [Function.comp_def,matching]
  rw [product_tensor (fun i => gates (a i)),tensor_trace]
  have he (i : Fin k) (e : Edge n p) : tickWeight (rate c u) e (a i e) (dt k) =
      (cost c k (a i e) : ℂ) * stamp (fun b => u (e,b)) (a i e) := by
    cases a i e <;> simp [cost,stamp,tickWeight,rate,Complex.real_smul,mul_assoc]
  simp only [he,prod_mul_distrib,weight,price,vertex,marked,Complex.ofReal_mul,
    Complex.ofReal_prod,site_complex]
  rw [Finset.prod_comm,Finset.prod_comm (f := fun i e => stamp (fun b => u (e,b)) (a i e)),
    mul_right_comm]
  rfl

open scoped Matrix.Norms.Operator in
theorem quantum (c : ℝ) (u : Tags (Edge n p)) :
    Tendsto (fun k => ∑ a : Web n p k, ((weight c a : ℂ) * marked u a).re)
      atTop (𝓝 (netZ 0 c (gridNet n p) u)) := by
  have h := (continuous_id.matrix_trace.tendsto _).comp (evolve c u)
  simpa only [Function.comp_def,id_eq,evaluation,Complex.re_sum] using!
    Complex.continuous_re.continuousAt.tendsto.comp h

end Clock
end Half
