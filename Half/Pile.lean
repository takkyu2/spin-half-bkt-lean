module

public import Half.TotalActivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! The signed readout on an alternating transfer word is controlled by total activity. -/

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


variable {ρ C D B : ℝ} {hr : Ready ρ a}


open Sensor (Lid clip)

omit [NeZero l] in
theorem interior_lid {u : ZMod l → ℝ} (h : Lid w u B) : Capped u B := by
  intro i
  have hh := h i
  have he : u i ^2 ≤ power (clip w u i) := by
    simpa [power,clip] using single_le_sum (f:=fun j => (clip w u i j)^2) (fun _ _ => sq_nonneg _)
      (mem_univ (0:ZMod w))
  exact (Real.sqrt_sq_eq_abs _).symm.le.trans ((Real.sqrt_le_sqrt he).trans hh)

theorem sum_hub (h : m = w*v) (f : Sites m l → ℝ) (hu : ∀ i, 0 ≤ f i) :
    (∑ i, ∑ y, f (hub h i y)) ≤ ∑ x, f x := by
  let g := fun i => ∑ y, f (i,y)
  let e : ZMod v → ZMod m := fun i => Modes.digits h (i,↑(mid w))
  have he : Function.Injective e := fun _ _ hh =>
    (Prod.mk.inj ((Modes.digits h).injective hh)).1
  rw [Fintype.sum_prod_type]
  exact (sum_image (f:=g) (s:=univ) he.injOn).symm.le.trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sum_nonneg fun _ _ => hu _))

theorem sum_roll [NeZero j] (h : m = span k*(2*j)) (b : Bool)
    (u : ZMod l → ℝ) (hu : Capped u B) (z : Photo a K m l) :
    roll h (left K) ((lens a K k b).total u) z ≤ B * (room k * population k b z) := by
  have hb := (abs_nonneg _).trans (hu 0)
  rw [roll_eq]
  have he (i : ZMod (2*j)) (y : ZMod l) :
      u y * (lens a K k b).read y (part h (left K) i z) ≤ B*|horizontal k b z (hub h i y)| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,lens_part]
    exact mul_le_mul_of_nonneg_right (hu _) (abs_nonneg _)
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun y _ => he i y) ?_
  simp only [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((sum_hub h (fun i => |horizontal k b z i|) (fun _ => abs_nonneg _)).trans
      (all_horizontal z k b)) hb

theorem pop_nn (k : ℕ) (b : Bool) (z : Photo a K m l) : 0 ≤ population k b z := by
  cases b <;> exact active_nn _ _


end Vortex

end Sheet
end Half
