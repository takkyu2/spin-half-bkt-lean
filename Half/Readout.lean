module

public import Half.Amplitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Block observations on a single time slice, and the true spin axis recovered from each color. -/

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

variable {a m l : ℕ} [NeZero a] [NeZero m] [NeZero l] [NeZero p]

variable {J : U → G n ↪ X} {D : ℝ}


def select (m : X → Bool) (j : G n ↪ X) (b : Bool) (y : G n) :=
  if m (j y) = b then unitMass n y else 0

def Balanced (m : X → Bool) (j : G n ↪ X) := ∀ b, ∑ y, select m j b y = 1/2
def coords (m : X → Bool) (j : G n ↪ X) (b : Bool) := put j (select m j b)
def component (m : X → Bool) (j : G n ↪ X) (b : Bool) := test (coords m j b)
def lengthSq (m : X → Bool) (j : G n ↪ X) (i : State X) := ∑ b, component m j b i ^2
def totalSq (m : X → Bool) (J : U → G n ↪ X) (i : State X) := ∑ u, lengthSq m (J u) i

variable {M : X → Bool}

omit [DecidableEq X] [Fintype X] [NeZero n] in
theorem select_size (m : X → Bool) (j : G n ↪ X) (b : Bool) (y : G n) :
    |select m j b y| ≤ unitMass n y := by
  have ha : 0 ≤ unitMass n y := by unfold unitMass; positivity
  unfold select
  split <;> simp [ha,abs_of_nonneg ha]

omit [Fintype X] in
theorem shown_color (M : X → Bool) (j : G n ↪ X) (b : Bool) (x : X) :
    coords M j b x ≠ 0 → M x = b := by
  intro he
  obtain ⟨y,hy⟩ := put_support he
  subst x
  rw [coords,put_here,select] at he
  split at he <;> simp_all

theorem component_eq (m : X → Bool) (j : G n ↪ X) (b : Bool) (i : State X) :
    component m j b i = ∑ y, select m j b y * spins j i y :=
  test_put ..

theorem component_bound (m : X → Bool) (j : G n ↪ X) (b : Bool) (i : State X) :
    |component m j b i| ≤ 1 := by
  rw [component_eq]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun y _ => ?_)).trans (mass_total n).le)
  rw [abs_mul,spins,val_abs,mul_one]
  exact select_size ..

theorem measured (m : X → Bool) (j : G n ↪ X) (b : Bool) (ρ : Polar.M X) :
    avg (mask m ρ) (fun i => component m j b i ^ 2) =
      avg (mask (fun _ => b) ρ) (fun i => component m j b i ^ 2) := by
  have he : diagonal (fun i => component m j b i ^ 2) =
      diagonal (test (coords m j b)) * diagonal (test (coords m j b)) := by
    simp only [diagonal_mul_diagonal,component,sq]
  rw [← avg_read,← avg_read,mask_read,mask_read,he,map_mul,map_mul,color_test (shown_color m j b)]

def off (m : X → Bool) (j : G n ↪ X) (b : Bool) (y : G n) :=
  select m j b y - unitMass n y / 2

omit [Fintype X] [DecidableEq X] in
theorem off_zero (h : Balanced M j) (b : Bool) : ∑ y, off M j b y = 0 := by
  simp only [off,sum_sub_distrib,← Finset.sum_div,h b,mass_total,sub_self]

omit [Fintype X] [DecidableEq X] [NeZero n] in
theorem off_size (m : X → Bool) (j : G n ↪ X) (b : Bool) (y : G n) :
    |off m j b y| = unitMass n y / 2 := by
  have h : 0 ≤ unitMass n y := by unfold unitMass; positivity
  unfold off select
  split
  · rw [abs_of_nonneg (by linarith)]; ring
  rw [zero_sub,abs_neg,abs_of_nonneg (by positivity)]

end Polar
end Half
