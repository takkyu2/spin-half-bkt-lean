module

public import Half.BoardWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Transfer from replicated-strip bounds to a mixed finite word with a seam. -/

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

set_option synthInstance.maxSize 512

variable {U : Type} [Fintype U] [Nonempty U] {w q j : ℕ} [NeZero w] [NeZero q] [NeZero j]

open Form Cylinder

variable (hr : Ready r a) (g : a*l ≤ side p) {c d t : ℝ}


def fabric (h : m = w*q) (f : ZMod q → Panel a U w l → ℝ) (z : Panel a U m l) :=
  ∑ i, f i (readSegments _ h z i)

omit [Nonempty U] in
theorem chain_fabric (h : m = w*q) (f : ZMod q → Panel a U w l → ℝ) :
    chain (fun i => op p k r (fun z => Real.exp (f i z))) =
      op p k r (fun z => Real.exp (fabric h f z)) := by
  rw [combined h p k r (fun i z => Real.exp (f i z))]
  simp only [fabric,Real.exp_sum]

theorem word_cost (h : m = w*q) (e : q = 2*j) (s : Bool)
    (f : ZMod q → Panel a U w l → ℝ) (C : ZMod q → ℝ)
    (hc : ∀ i, sample hr p (fun z => Real.exp (f i z)) j ≤
      Real.exp (q * C i + c) * freeZ 0 (2*r) (dim a m) p) :
    (law hr g m s U).Cost (fabric h f) ((∑ i, C i) + c) := by
  rw [cost_iff,Real.exp_add,mul_assoc]
  let T := Real.exp c * freeZ 0 (2*r) (dim a m) p
  let L := register r (dim_side hr.ge m) p s (fun z => Real.exp (fabric h f z))
  let u := fun i => Real.exp (-C i)
  rw [← div_le_iff₀' (Real.exp_pos _),div_eq_mul_inv,mul_comm,← Real.exp_neg]
  refine le_of_forall_gt_imp_ge_of_dense fun d hd => ?_
  have hh (i : ZMod q) : ∀ᶠ k in atTop,
      Form.moment (u i • op p k r (fun z => Real.exp (f i z))) j ≤ d := by
    simp only [moment_scale]
    apply (Tendsto.const_mul _ (sample_limit hr (fun z => Real.exp (f i z)) p j
      (NeZero.ne _))).eventually_le_const
    apply lt_of_le_of_lt _ hd
    refine (mul_le_mul_of_nonneg_left (hc i) (pow_pos (Real.exp_pos _) _).le).trans_eq ?_
    rw [← e,← Real.exp_nat_mul,← mul_assoc,← Real.exp_add,
      show (q:ℝ) * -C i + (q*C i+c) = c by ring]
  refine le_of_tendsto ((register_limit hr.nn (dim_side hr.ge m) p s
    (fun z => Real.exp (fabric h f z))).const_mul _) ?_
  filter_upwards [eventually_all.mpr hh] with k hk
  have hw := board_max e (fun i => u i • op p k r (fun z => Real.exp (f i z))) _
    (hol_orth p k s) hk
  rw [chain_smul,chain_fabric h,Matrix.smul_mul,trace_smul,smul_eq_mul] at hw
  simpa only [u,← Real.exp_sum,sum_neg_distrib] using! hw

end Sheet
end Half
