module

public import Half.Mass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The physical finite subprobability used for the twisted and untwisted tests. -/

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

def law (hr : Ready r a) (g : a*l ≤ side p) (m : ℕ) [NeZero m] (d : Bool)
    (U : Type) [Fintype U] [Nonempty U] : Mass (Panel a U m l) where
  val z := payment r (dim_side hr.ge m) p d z / freeZ 0 (2*r) (dim a m) p
  nn z := div_nonneg (payment_nn ..) (freeZ_pos ..).le
  total := by
    rw [← Finset.sum_div,payment_total hr.nn hr.even _ g,div_le_one (freeZ_pos ..)]
    exact boxZ_le (by have := hr.nn; positivity) ..

def prob (hr : Ready r a) (m l : ℕ) [NeZero m] [NeZero l] (U : Type)
    [Fintype U] [Nonempty U] := law hr (dim_side hr.ge l).ge m false U

theorem full (hr : Ready r a) (g : a*l ≤ side p) (m : ℕ) [NeZero m] :
    ∑ z, (law hr g m false U).val z = 1 := by
  simp only [law,← Finset.sum_div,payment_total hr.nn hr.even _ g]
  exact div_self (freeZ_pos ..).ne'

theorem total_law (m : ℕ) [NeZero m] (d : Bool) :
    ∑ z, (law hr g m d U).val z =
      boxZ 0 (2*r) (dim a m) p (angle d) 0 / freeZ 0 (2*r) (dim a m) p := by
  simp only [law,← Finset.sum_div,payment_total hr.nn hr.even _ g]

theorem law_avg (d : Bool) (f : Panel a U m l → ℝ) :
    (law hr g m d U).avg f = register r (dim_side hr.ge m) p d f /
      freeZ 0 (2*r) (dim a m) p := by
  simp only [Mass.avg,register,law,Finset.sum_div,div_mul_eq_mul_div]
  exact sum_congr rfl fun _ _ => by rw [mul_comm]

theorem cost_iff (d : Bool) (f : Panel a U m l → ℝ) (c : ℝ) :
    (law hr g m d U).Cost f c ↔
      register r (dim_side hr.ge m) p d (fun z => Real.exp (f z)) ≤
        Real.exp c * freeZ 0 (2*r) (dim a m) p := by
  rw [Mass.Cost,Mass.sumExp,law_avg,div_le_iff₀ (freeZ_pos ..)]

theorem law_limit (d : Bool) (f : Panel a U m l → ℝ) :
    Tendsto (fun k => (op p k r f * hol p k d).trace) atTop
      (𝓝 ((law hr g m d U).avg f * freeZ 0 (2*r) (dim a m) p)) := by
  rw [law_avg,div_mul_cancel₀ _ (freeZ_pos ..).ne']
  exact register_limit hr.nn ..

def roll (h : m = w*(2*j)) (σ : Equiv.Perm U)
    (f : Panel a U w l → ℝ) (z : Panel a U m l) :=
  ∑ i, alt j f (f ∘ (mirror σ).symm) i (readSegments _ h z i)

omit [Fintype U] [Nonempty U] [NeZero l] in
theorem copies_exp (h : m = w*(2*j)) (σ : Equiv.Perm U)
    (f : Panel a U w l → ℝ) :
    copies h σ (fun z => Real.exp (f z)) = fun z => Real.exp (roll h σ f z) := by
  funext z
  rw [copies,roll,Real.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  unfold alt
  split <;> rfl

end Sheet
end Half
