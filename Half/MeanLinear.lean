module

public import Half.GroupLinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Orthogonal relabelings and overlapping families of block averages. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Mass

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J] {C c d : ℝ}
  {P : Mass Ω} {X : I → Ω → ℝ} {v : I → ℝ}


theorem Linear.scale (h : P.Linear X C v) (b : ℝ) :
    P.Linear (fun i z => b*X i z) C (fun i => v i*b^2) := by
  refine ⟨fun i => mul_nonneg (h.nn _) (sq_nonneg _),?_⟩
  intro t
  simpa only [mul_pow,mul_assoc,mul_comm,mul_left_comm] using! h.price fun i => t i*b

theorem Linear.average [Nonempty J] (f : J → I → Ω → ℝ)
    (h : ∀ j, P.Linear (f j) C v)
    (he : ∀ i z, ∑ j, f j i z = Fintype.card J * X i z) : P.Linear X C v := by
  have hp : 0 < (Fintype.card J:ℝ) := by positivity
  refine ⟨(h (Classical.arbitrary J)).nn,fun t => ?_⟩
  refine P.holder (fun _ : J => (Fintype.card J:ℝ)⁻¹) (fun _ => by positivity) ?_
    (fun j z => ∑ i, t i * f j i z) (fun _ => C + ∑ i, v i * t i ^2)
    (fun j => (h j).price t) ?_ ?_
  · simp [hp.ne']
  · intro z
    rw [← Finset.mul_sum,sum_comm (s:=univ (α:=J)),Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [← Finset.mul_sum,he,mul_left_comm (t i),inv_mul_cancel_left₀ hp.ne']
  rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel_left₀ hp.ne']

theorem Linear.choose (h : P.Linear X C v) (e : J ≃ I) :
    P.Linear (fun j => X (e j)) C (fun j => v (e j)) := by
  refine ⟨fun j => h.nn _,fun t => ?_⟩
  have hm := h.price (t ∘ e.symm)
  simpa only [← Equiv.sum_comp e,Function.comp_apply,Equiv.symm_apply_apply] using! hm

end Mass
end Half
