module

public import Half.Patch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact disturbance coefficients. The mixed term contains only internal edges. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY hiding step

namespace Polar

open Matrix NormedSpace
open scoped Matrix

variable {X Y E I : Type} [Fintype X] [DecidableEq X] [Fintype Y]
  [Fintype E] [Fintype I] [DecidableEq I] {n p : ℕ} {b r : ℝ}

variable {U : Type} [Fintype U]

open Modes

variable [NeZero n] {T : Mesh X} {j : G n ↪ X} {ρ : M X} {K : ℕ}


def same (T : Mesh X) (j : G n ↪ X) (ρ : M X) :=
  ∑ b, ∑ x, (inBox j x + inBox j (T b x))/2 * read ρ (flipPair x (T b x))

def cross (T : Mesh X) (j : G n ↪ X) (ρ : M X) (b : Bool) :=
  ∑ x, inBox j x * inBox j (T b x) * read ρ (zz x (T b x))

def standing (j : G n ↪ X) (k : G n) (t : Bool) := put j (φ k t)

theorem Patch.two (h : Patch T j) (ρ : M X) (k : G n) :
    ∑ t, charge (links T) ρ (standing j k t) =
      same T j ρ + ∑ b, axis k b * cross T j ρ b := by
  simp only [standing,charge_split,same,cross,Finset.mul_sum,← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_div,sum_add_distrib,
    put_phi_sq,put_phi_sq,h.put_phi_adj]
  ring

def probeMode (K : ℕ) (j : G n ↪ X) (k : G n) (t : Bool) (x : X) :=
  A K (γ k) * standing j k t x

theorem charge_mul (T : Mesh X) (ρ : M X) (v : X → ℝ) (d : ℝ) :
    charge (links T) ρ (fun x => d * v x) = d^2 * charge (links T) ρ v :=
  times_charge d (links T) ρ (fun _ : Unit => v) ()

theorem Patch.sum_charge (h : Patch T j) (he : Even n) (ρ : M X) (K : ℕ) :
    ∑ k, ∑ t, charge (links T) ρ (probeMode K j k t) =
      I₀ n K / 8 * same T j ρ + I₂ n K / 8 * (∑ b, cross T j ρ b) := by
  have hh (k : G n) :
      ∑ t, charge (links T) ρ (probeMode K j k t) =
        Modes.U K (γ k) * same T j ρ + ∑ b, (axis k b * Modes.U K (γ k)) * cross T j ρ b := by
    unfold probeMode
    simp only [charge_mul,A_sq _ (abs_gamma k),← Finset.mul_sum,h.two]
    rw [mul_add,Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [hh]
  rw [sum_add_distrib,← Finset.sum_mul,sum_U he,sum_comm]
  simp only [← Finset.sum_mul,sum_axis_U he,Finset.mul_sum]

end Polar
end Half
