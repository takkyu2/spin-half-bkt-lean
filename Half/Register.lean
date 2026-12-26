module

public import Half.PanelOp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Side-by-side arbitrary panel insertions with optional quarter-turn seam. -/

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


omit [Nonempty U] in
theorem combined (h : m = w*j) (p k : ℕ) (r : ℝ)
    (f : ZMod j → Panel a U w l → ℝ) :
    chain (fun x => op p k r (f x)) =
      op (m := m) p k r (fun z => ∏ x, f x (readSegments _ h z x)) := by
  simp only [op_eq]
  rw [chain_sum]
  symm
  refine Fintype.sum_equiv (readSegments _ h) _ _ fun z => ?_
  rw [chain_smul,slab,chained h]
  rfl

def register (r : ℝ) (h : side n = a*m) (p : ℕ) (d : Bool) (f : Panel a U m l → ℝ) :=
  ∑ z, f z * payment r h p d z

omit [Nonempty U] in
theorem register_limit (hr : 0 ≤ r) (h : side n = a*m) (p : ℕ)
    (d : Bool) (f : Panel a U m l → ℝ) :
    Tendsto (fun k => (op p k r f * hol p k d).trace) atTop (𝓝 (register r h p d f)) := by
  simp only [op_eq,Finset.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul,register]
  exact tendsto_finsetSum _ fun z _ => (slab_limit hr h p d z).const_mul _

omit [Nonempty U] in
theorem unseamed (hr : 0 ≤ r) (h : side n = a*m) (p : ℕ) (f : Panel a U m l → ℝ) :
    Tendsto (fun k => (op p k r f).trace) atTop (𝓝 (register r h p false f)) := by
  simpa only [hol_zero,mul_one] using register_limit hr h p false f

theorem register_abs (r : ℝ) (h : side n = a*m) (p : ℕ) (d : Bool)
    {f g : Panel a U m l → ℝ} (he : ∀ z, |f z| ≤ g z) :
    |register r h p d f| ≤ register r h p d g := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [abs_mul,abs_of_nonneg (payment_nn ..)]
  exact mul_le_mul_of_nonneg_right (he z) (payment_nn ..)

def spinTile (a : ℕ) [NeZero a] (σ : Equiv.Perm U) :=
  (rotateData a).prodCongr σ

def spinPanel (σ : Equiv.Perm U) : Equiv.Perm (Panel a U m l) :=
  (Equiv.refl _).arrowCongr ((Equiv.refl _).arrowCongr (spinTile a σ))

omit [Nonempty U] in
theorem slab_spin (p k : ℕ) (r : ℝ) (σ : Equiv.Perm U) (z : Panel a U m l) :
    hol p k true * slab p k r z = slab p k r (spinPanel σ z) * hol p k true := by
  apply sew
  intro x
  rw [chip,chip,Matrix.mul_smul,Matrix.smul_mul,letter_rotate]
  rfl

omit [Nonempty U] in
theorem op_spin (p k : ℕ) (r : ℝ) (σ : Equiv.Perm U) (f : Panel a U m l → ℝ) :
    hol p k true * op p k r f = op p k r (f ∘ (spinPanel σ).symm) * hol p k true := by
  rw [op_eq,op_eq,Finset.mul_sum,Finset.sum_mul]
  refine Fintype.sum_equiv (spinPanel σ) _ _ fun z => ?_
  rw [Function.comp_apply,Equiv.symm_apply_apply,Matrix.mul_smul,Matrix.smul_mul,
    slab_spin p k r σ]

end Sheet
end Half
