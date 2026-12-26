module

public import Half.Population
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Quadratic exponential estimates and their transport under bijective changes of coordinates. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


open Phase
variable {m l a K k n j r s t : ℕ} {x y z : P} {b c : Bool}


variable [NeZero a] [NeZero m] [NeZero l] {w v : ℕ} [NeZero w] [NeZero v]

set_option synthInstance.maxSize 512


set_option exponentiation.threshold 5000

variable {ρ C D B : ℝ} {hr : Ready ρ a}


variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]
  {F : Ω → I → ℝ} {p : Mass Ω}

def test (F : Ω → I → ℝ) (u : I → ℝ) (z : Ω) := ∑ i, u i * F z i

def Tame (p : Mass Ω) (F : Ω → I → ℝ) (B C D : ℝ) :=
  ∀ u : I → ℝ, Capped u B → p.Cost (test F u) (D*power u+C)

theorem power_equiv (e : I ≃ J) (u : J → ℝ) :
    power (fun i => u (e i)) = power u := Equiv.sum_comp e (fun j => u j ^ 2)

omit [Fintype Ω] in
theorem test_smul (F : Ω → I → ℝ) (u : I → ℝ) (s : ℝ) (z : Ω) :
    test F (s • u) z = s * test F u z := by
  simp only [test,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

theorem Tame.scaled (h : Tame p F B C D) {E : ℝ} {u : I → ℝ} (s : ℝ)
    (hu : Capped u E) (he : |s| * E ≤ B) :
    p.Cost (test F (s • u)) (D*(s^2*power u)+C) := by
  rw [← power_smul]
  exact h _ (fun i => by
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_left (hu _) (abs_nonneg _)).trans he)

theorem Tame.reindex {G : Ω → J → ℝ} (h : Tame p F B C D) (e : I ≃ J)
    (he : ∀ z i, F z i = G z (e i)) : Tame p G B C D := by
  intro u hu
  have ht := h (fun i => u (e i)) (fun i => hu (e i))
  rw [power_equiv] at ht
  refine ht.mono (fun z => le_of_eq ?_) le_rfl
  rw [test,test,← Equiv.sum_comp e]
  exact sum_congr rfl fun i _ => by rw [he]

theorem Tame.relax {C' D' : ℝ} (h : Tame p F B C D) (hc : C ≤ C') (hd : D ≤ D') :
    Tame p F B C' D' := fun u hu => (h u hu).weaken
  (add_le_add (mul_le_mul_of_nonneg_right hd (power_nn u)) hc)

theorem Tame.flip {G : Photo a K m l → Sites m l → ℝ} {H : Photo a K l m → Sites l m → ℝ}
    (h : Tame (prob hr l m (Label K)) H B C D)
    (he : ∀ z i, H (exchangePhoto z) i.swap = G z i) :
    Tame (prob hr m l (Label K)) G B C D := by
  intro u hu
  have ht := h (fun i => u i.swap) (fun i => hu i.swap)
  have hp : power (fun i : Sites l m => u i.swap) = power u :=
    power_equiv (Equiv.prodComm _ _) u
  rw [hp] at ht
  unfold Mass.Cost Mass.sumExp
  rw [turn_avg hr (rightAngle K)]
  refine le_trans (le_of_eq ?_) ht
  congr 1
  funext z
  simp only [Function.comp_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun i => ?_
  have hh := he ((turned (rightAngle K)).symm z) i
  rw [exchangePhoto,Equiv.apply_symm_apply] at hh
  rw [← hh]; rfl


end Vortex

end Sheet
end Half
