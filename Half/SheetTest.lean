module

public import Half.AllBands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Mixed and uniform costs for fields of translated strip observables. -/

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

namespace Sensor

variable (A : Sensor a w U)

variable {s : ℕ} [NeZero s] (d₀ : Bool) (σ : Equiv.Perm U) {B D x : ℝ}


def eval (d₀ : Bool) (σ : Equiv.Perm U) (z : Panel a U m l) (v : Modes.R m l) :=
  A.read v.2 (view w d₀ σ v.1 z)

def score (d₀ : Bool) (σ : Equiv.Perm U) (v : Modes.R m l → ℝ) (z : Panel a U m l) :=
  ∑ i, v i * A.eval d₀ σ z i

omit [Fintype U] [Nonempty U] in
theorem score_eq (v : Modes.R m l → ℝ) :
    A.score d₀ σ v = sweep d₀ σ (fun x => A.total (fun y => v (x,y))) := by
  funext z
  rw [score,Fintype.sum_prod_type]
  rfl

theorem finite (h : w = 2*q) (e : s = w*2) (b : m = s*(2*j))
    (v : Modes.R m l → ℝ)
    (hc : ∀ i, (kit hr g w U).costs (A.total ((s:ℝ) • fun y => v (i,y)))
      (D * power ((s:ℝ) • fun y => v (i,y)))) :
    (law hr g m d₀ U).Cost (A.score d₀ σ v) (s*D*power v + leak r p a m) := by
  rw [A.score_eq]
  have hs : 0 < (s:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have he : (∑ i, D * power ((s:ℝ) • fun y => v (i,y))) / s = s * D * power v := by
    simp only [power_smul]
    simp only [power,← Finset.mul_sum,Fintype.sum_prod_type]
    field_simp
  rw [← he]
  apply mixed_sweep hr g d₀ σ h e b
  intro i; rw [← A.scale]
  exact hc _

theorem uniform (h : w = 2*q) (e : s = w*2) (b : m = s*(4*j))
    (v : ZMod l → ℝ) (hu : 0 < x) (hx : x ≤ 1/10^6)
    (ht : rent r (dim a (q*(2*j))) p ≤ j/4)
    (hc : (kit hr g w U).costs (A.total ((s/x) • v)) 2) :
    (law hr g m d₀ U).Cost (A.score d₀ σ (fun i => v i.2))
      ((↑(4*j:ℕ):ℝ)*(10^11*x^2)+40) := by
  rw [A.score_eq]
  apply uniform_sweep hr g d₀ σ h e b (A.total v)
  have hh := full_word hr g h e b d₀ _ hc (A.odd hr _ _) hu hx ht
  rwa [A.scale,smul_smul,mul_div_cancel₀ _ hu.ne'] at hh

end Sensor

end Sheet
end Half
