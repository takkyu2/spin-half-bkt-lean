module

public import Half.Panel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Real linear kernel of an arbitrary panel, its reflection and seam covariance. -/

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

variable {U : Type} [Fintype U] [Nonempty U] {w q j : ℕ} [NeZero w] [NeZero q] [NeZero j]


set_option synthInstance.maxSize 512

def op (p k : ℕ) (r : ℝ) : (Panel a U m l → ℝ) →ₗ[ℝ] TM p k where
  toFun f := ∑ z, f z • slab p k r z
  map_add' f g := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' c g := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply,
    Finset.smul_sum]

omit [Nonempty U] in
theorem op_eq (p k : ℕ) (r : ℝ) (f : Panel a U m l → ℝ) :
    op p k r f = ∑ z, f z • slab p k r z := rfl

theorem op_one (ha : Even a) (g : a*l ≤ side p) (k : ℕ) (r : ℝ) :
    op p k r (1 : Panel a U m l → ℝ) = bare p k r ^ (a*m) := by
  rw [op_eq,← Equiv.sum_comp (separate a U m l).symm,Fintype.sum_prod_type,
    ← ribbon_total ha g m k r]
  refine sum_congr rfl fun v _ => ?_
  simp only [Pi.one_apply,one_smul,slab_eq]
  change (∑ _ : Grid U m l, lot U ^ (m*l) • ribbon p k r v) = _
  rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,lot_count,one_smul]

def reflectTile (a : ℕ) [NeZero a] (σ : Equiv.Perm U) :=
  (permute (reflect a)).prodCongr σ

def mirror (σ : Equiv.Perm U) : Equiv.Perm (Panel a U m l) :=
  (show Equiv.Perm (ZMod m) from ⟨rev,rev,rev_rev,rev_rev⟩).arrowCongr
    ((Equiv.refl _).arrowCongr (reflectTile a σ))

omit [Fintype U] [Nonempty U] [NeZero m] [NeZero l] in
theorem mirror_apply (σ : Equiv.Perm U) (z : Panel a U m l) (x : ZMod m) (y : ZMod l) :
    mirror σ z x y = reflectTile a σ (z (rev x) y) := rfl

omit [Nonempty U] in
theorem slab_mirror (p k : ℕ) (r : ℝ) (σ : Equiv.Perm U) (z : Panel a U m l) :
    (slab p k r z)ᵀ = slab p k r (mirror σ z) := by
  simp only [slab,chain_tr,chip,transpose_smul,letter_tr]
  rfl

omit [Nonempty U] in
theorem op_mirror (p k : ℕ) (r : ℝ) (σ : Equiv.Perm U) (f : Panel a U m l → ℝ) :
    (op p k r f)ᵀ = op p k r (f ∘ (mirror σ).symm) := by
  rw [op_eq,op_eq,transpose_sum]
  refine Fintype.sum_equiv (mirror σ) _ _ fun z => ?_
  rw [Function.comp_apply,Equiv.symm_apply_apply,transpose_smul,slab_mirror p k r σ]

end Sheet
end Half
