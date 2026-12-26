module

public import Half.Sweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Uniform averaging of the origin of the band partition. -/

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

variable {s t' : ℕ} [NeZero s] [NeZero t']


theorem equal_parts {Ω : Type} [Fintype Ω] (P : Mass Ω) (F : Ω → ℝ)
    (f : ZMod s → Ω → ℝ) (C : ZMod s → ℝ) (hc : ∀ i, P.Cost (f i) (C i))
    (he : ∀ z, (∑ i, f i z) = s * F z) (ht : ∑ i, C i ≤ s * c) : P.Cost F c := by
  have hs : 0 < (s:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  refine Mass.holder P (fun _ : ZMod s => (s:ℝ)⁻¹) (fun _ => by positivity)
    (by simp [ZMod.card,hs.ne']) f C hc ?_ ?_
  · intro z
    rw [← Finset.mul_sum,he,inv_mul_cancel_left₀ hs.ne']
  rw [← Finset.mul_sum,inv_mul_le_iff₀ hs]; exact ht

variable (d₀ : Bool) (σ : Equiv.Perm U)

omit [NeZero q] in
theorem sweep_cost (h : w = 2*q) (e : s = w*2) (b : m = s*t')
    (f : ZMod m → Panel a U w l → ℝ) (C : ZMod s → ℝ)
    (hc : ∀ u, (law hr g m d₀ U).Cost
      (bands h e b (fun i => (s:ℝ) • f (digits b (i,u)))) (C u))
    (ht : ∑ u, C u ≤ s * c) : (law hr g m d₀ U).Cost (sweep d₀ σ f) c := by
  refine equal_parts (law hr g m d₀ U) (sweep d₀ σ f)
    (fun u => bands h e b (fun i => (s:ℝ) • f (digits b (i,u))) ∘
      travel d₀ σ (u.val:ZMod m)) C ?_ (sweep_eq h e b d₀ σ f) ht
  intro u
  exact travel_cost hr g d₀ σ (u.val:ZMod m) _ (hc u)

theorem mixed_sweep (h : w = 2*q) (e : s = w*2) (b : m = s*(2*j))
    (f : ZMod m → Panel a U w l → ℝ) (C : ZMod m → ℝ)
    (hc : ∀ i, (kit hr g w U).costs ((s:ℝ) • f i) (C i)) :
    (law hr g m d₀ U).Cost (sweep d₀ σ f) ((∑ i, C i) / s + leak r p a m) := by
  refine sweep_cost hr g d₀ σ h e b f (fun u =>
    (∑ i, C (digits b (i,u))) + leak r p a m)
    (fun u => mixed_word hr g h e b rfl d₀ _ _ (fun i => hc _)) ?_
  have hs : 0 < (s:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_add,
    mul_div_cancel₀ _ hs.ne',sum_comm,← Equiv.sum_comp (digits b) C,Fintype.sum_prod_type]

omit [NeZero q] in
theorem uniform_sweep (h : w = 2*q) (e : s = w*2) (b : m = s*(4*j))
    (f : Panel a U w l → ℝ) (hc : (law hr g m d₀ U).Cost
      (bands h e b (fun _ => (s:ℝ) • f)) c) :
    (law hr g m d₀ U).Cost (sweep d₀ σ (fun _ => f)) c := by
  apply sweep_cost hr g d₀ σ h e b (fun _ => f) (fun _ => c) (fun _ => hc)
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]

end Sheet
end Half
