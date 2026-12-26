module

public import Half.Film
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The transfer of a finite strip and the positive limiting law of a full trace. -/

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

open Modes hiding R

variable [NeZero a] [NeZero m] [NeZero l]


def ribbon (p k : ℕ) (r : ℝ) (z : Film a m l) :=
  chain fun x => letter p k r (z x)

theorem ribbon_evaluation (hr : 0 ≤ r) (h : side n = a*m) (p k : ℕ) (d : Bool)
    (z : Film a m l) :
    (ribbon p k r z * hol p k d).trace = batch a l ^ m * approx r d (wall h p z) k := by
  rw [ribbon]
  simp only [letter,chain_smul,prod_const,card_univ,ZMod.card,Matrix.smul_mul,trace_smul,
    smul_eq_mul]
  rw [← cable hr,chained h]
  simp only [wall,Equiv.symm_apply_apply]
  rfl

theorem receipt (hr : 0 ≤ r) (h : side n = a*m) (p : ℕ) (d : Bool)
    (z : Film a m l) :
    Tendsto (fun k => (ribbon p k r z * hol p k d).trace) atTop (𝓝 (weight r h p d z)) := by
  simp_rw [ribbon_evaluation hr h]
  exact (physical_limit r d _).const_mul _

theorem ribbon_total (ha : Even a) (g : a*l ≤ side p) (m : ℕ) [NeZero m] (k : ℕ) (r : ℝ) :
    ∑ z : Film a m l, ribbon p k r z = bare p k r ^ (a*m) := by
  unfold ribbon
  rw [← chain_sum (fun _ : ZMod m => letter (l := l) (a := a) p k r)]
  simp only [letter_total ha g,plain,pow_mul]

theorem weight_total (hr : 0 ≤ r) (ha : Even a) (h : side n = a*m)
    (g : a*l ≤ side p) (d : Bool) :
    ∑ z : Film a m l, weight r h p d z = boxZ 0 (2*r) n p (angle d) 0 := by
  have he := tendsto_finsetSum (s := univ) fun z _ => receipt hr h p d (l := l) z
  simp only [← trace_sum,← Finset.sum_mul,ribbon_total ha g,← h] at he
  exact tendsto_nhds_unique he (total_limit hr n p d)

end Sheet
end Half
