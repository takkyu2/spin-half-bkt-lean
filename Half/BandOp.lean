module

public import Half.Copies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The real strip estimates apply directly to the microscopic measured ensemble. -/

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


variable (hr : Ready r a) (g : a*l ≤ side p)

def sample (hr : Ready r a) (p : ℕ) (f : Panel a U w l → ℝ) (j : ℕ) : ℝ :=
  if h : j ≠ 0 then
    let _ : NeZero j := ⟨h⟩
    register r (dim_side hr.ge (w*(2*j))) p false (copies rfl (Equiv.refl _) f)
  else 0

omit [Nonempty U] in
theorem sample_limit (f : Panel a U w l → ℝ) (p : ℕ) :
    Sample (fun k => op p k r f) (sample hr p f) := by
  intro j hj
  let _ : NeZero j := ⟨hj⟩
  rw [sample,dite_eq_left hj]
  exact repeated hr.nn rfl _ _ _ _

def kit (hr : Ready r a) (g : a*l ≤ side p) (w : ℕ) [NeZero w]
    (U : Type) [Fintype U] [Nonempty U] :
    Kit (Ribbon p) (Panel a U w l) where
  op k := op p k r
  radius := bulk (2*r) p ^ (a*w)
  pos := pow_pos (bulk_pos (by have := hr.nn; positivity) _) _
  start k := by
    rw [op_one hr.even g]
    obtain ⟨b,hb⟩ := hr.even.mul_right w
    refine ⟨bare p k r ^ b,?_⟩
    rw [hb,pow_add,((bare_symm p k r).pow b).eq]
  short := by
    simp only [op_one hr.even g]
    exact short_pow hr.nn p _
  samples := sample hr p
  limit f := sample_limit hr f p
  dom a b he n hn := by
    let _ : NeZero n := ⟨hn⟩
    rw [sample,sample,dite_eq_left hn,dite_eq_left hn]
    exact (le_abs_self _).trans (register_abs _ _ _ _ (copies_le _ _ he))

theorem kit_odd (σ : Equiv.Perm U) (f : Panel a U w l → ℝ)
    (h : ∀ z, f (mirror σ z) = - f z) :
    (kit hr g w U).Odd f := by
  intro k F
  change (op p k r (F ∘ f))ᵀ = op p k r _
  rw [op_mirror p k r σ]
  apply congrArg (op p k r)
  funext z
  obtain ⟨x,rfl⟩ := (mirror σ).surjective z
  rw [Function.comp_apply,Equiv.symm_apply_apply,Function.comp_apply,h,neg_neg]

omit [NeZero q] in
theorem kit_blank (he : w = 2*q) :
    (kit hr g w U).Blank (fun k => bare p k r ^ (a*q)) (bulk (2*r) p ^ (a*q)) := by
  refine ⟨pow_pos (bulk_pos (by have := hr.nn; positivity) _) _,?_,short_pow hr.nn _ _,
    fun k => (bare_symm p k r).pow _,?_⟩
  · change _ ^ (a*w) = _
    rw [← pow_mul,show a*w = a*q*2 by rw [he]; ring]
  intro k
  change op p k r (1 : Panel a U w l → ℝ) = _
  rw [op_one hr.even g,← pow_mul,show a*w = a*q*2 by rw [he]; ring]

end Sheet
end Half
