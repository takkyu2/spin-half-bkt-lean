module

public import Half.Invariance
public import Half.Hilbert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Horizontal cuts of a panel and the doubled half with reflected rows. -/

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


section
omit [Fintype U] [Nonempty U]

def rowsAt (h : l = q*j) (i : ZMod j) (z : Panel a U m l) : Panel a U m q :=
  fun x y => z x (digits h (i,y))

def up (σ : Equiv.Perm U) (z : Panel a U m l) : Panel a U m l :=
  (turned (Equiv.refl U)).symm ((mirror σ).symm (turned (Equiv.refl U) z))

def twin (σ : Equiv.Perm U) (f : Panel a U m l → ℝ) (z : Panel a U m (l*2)) :=
  f (rowsAt (q := l) rfl 0 z) + f (up σ (rowsAt (q := l) rfl 1 z))

def stack (h : l = q*j) (f : ZMod j → Panel a U m q → ℝ) (z : Panel a U m l) :=
  ∑ i, f i (rowsAt h i z)

def readY (f : Panel a U m l → ℝ) := f ∘ (turned (Equiv.refl U)).symm

omit [NeZero m] in
theorem cut_turn (h : l = q*j) (i : ZMod j) (z : Panel a U l m) :
    rowsAt h i ((turned (Equiv.refl U)).symm z) =
    (turned (Equiv.refl U)).symm (readSegments _ h z i) := rfl

omit [NeZero m] in
theorem stack_read (h : l = q*j) (f : ZMod j → Panel a U m q → ℝ) (z : Panel a U l m) :
    Real.exp (readY (stack h f) z) = ∏ i, Real.exp (readY (f i) (readSegments _ h z i)) := by
  simp only [readY,Function.comp_apply,stack,cut_turn,Real.exp_sum]

omit [NeZero m] in
theorem twin_read (σ : Equiv.Perm U) (f : Panel a U m l → ℝ) (z : Panel a U (l*2) m) :
    Real.exp (readY (twin σ f) z) =
    copies (w := l) (j := 1) rfl σ (fun v => Real.exp (readY f v)) z := by
  rw [readY,Function.comp_apply,twin,cut_turn,cut_turn,up,Equiv.apply_symm_apply,Real.exp_add,copies,
    ← Equiv.prod_comp (idx 2),Fin.prod_univ_two]
  have h₀ : idx 2 0 = 0 := rfl
  have h₁ : idx 2 1 = 1 := rfl
  rw [h₀,h₁]
  have h : lowDigit (show 2=2*1 from rfl) 1 = 1 := map_one _
  simp only [alt,map_zero,ite_true,h,one_ne_zero,ite_false]
  rfl
end

def tested (p k : ℕ) (r : ℝ) (f : Panel a U m l → ℝ) :=
  op p k r (fun z => Real.exp (readY f z))

omit [Nonempty U] in
theorem stack_op (h : l = q*j) (f : ZMod j → Panel a U m q → ℝ) :
    tested p k r (stack h f) = chain (fun i => tested p k r (f i)) := by
  unfold tested
  rw [combined h p k r (fun i z => Real.exp (readY (f i) z))]
  exact congrArg _ (funext (stack_read h f))

omit [Nonempty U] in
theorem twin_op (σ : Equiv.Perm U) (f : Panel a U m l → ℝ) :
    tested p k r (twin σ f) = tested p k r f * (tested p k r f)ᵀ := by
  unfold tested
  simp only [twin_read,tiled_op,pow_one]

theorem tested_limit (f : Panel a U m l → ℝ) :
    Tendsto (fun k => (tested (dim a m) k r f).trace) atTop
      (𝓝 ((prob hr m l U).sumExp f * freeZ 0 (2*r) (dim a l) (dim a m))) := by
  rw [Mass.sumExp,turn_avg hr (Equiv.refl U),prob,law_avg,div_mul_cancel₀ _ (freeZ_pos ..).ne']
  exact unseamed hr.nn _ _ _

end Sheet
end Half
